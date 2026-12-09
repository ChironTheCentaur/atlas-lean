/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7BbLo10bbaCore

/-!
# Mixed Odd Chunk 6 for `[0.51425,0.515]x[1.351875,1.352812]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [6..6]` for `m7bblo_10bba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m7bblo_10bba_od6_0 :
    m7bblo_10bba_odBoxOk 6
      ⟨56, 57, 8, 41, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od6_1 :
    m7bblo_10bba_odBoxOk 6
      ⟨114, 115, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od6_2 :
    m7bblo_10bba_odBoxOk 6
      ⟨115, 116, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od6_3 :
    m7bblo_10bba_odBoxOk 6
      ⟨116, 117, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od6_4 :
    m7bblo_10bba_odBoxOk 6
      ⟨117, 118, 16, 41, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od6_5 :
    m7bblo_10bba_odBoxOk 6
      ⟨118, 119, 16, 41, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od6_6 :
    m7bblo_10bba_odBoxOk 6
      ⟨238, 239, 32, 41, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od6_7 :
    m7bblo_10bba_odBoxOk 6
      ⟨239, 240, 32, 41, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od6_8 :
    m7bblo_10bba_odBoxOk 6
      ⟨240, 241, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od6_9 :
    m7bblo_10bba_odBoxOk 6
      ⟨241, 242, 32, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od6_10 :
    m7bblo_10bba_odBoxOk 6
      ⟨484, 485, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od6_11 :
    m7bblo_10bba_odBoxOk 6
      ⟨485, 486, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od6_12 :
    m7bblo_10bba_odBoxOk 6
      ⟨486, 487, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od6_13 :
    m7bblo_10bba_odBoxOk 6
      ⟨487, 488, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od6_14 :
    m7bblo_10bba_odBoxOk 6
      ⟨488, 489, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od6_15 :
    m7bblo_10bba_odBoxOk 6
      ⟨489, 490, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od6_16 :
    m7bblo_10bba_odBoxOk 6
      ⟨490, 491, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od6_17 :
    m7bblo_10bba_odBoxOk 6
      ⟨491, 492, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od6_18 :
    m7bblo_10bba_odBoxOk 6
      ⟨492, 493, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od6_19 :
    m7bblo_10bba_odBoxOk 6
      ⟨493, 494, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od6_20 :
    m7bblo_10bba_odBoxOk 6
      ⟨247, 248, 32, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od6_21 :
    m7bblo_10bba_odBoxOk 6
      ⟨248, 249, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od6_22 :
    m7bblo_10bba_odBoxOk 6
      ⟨249, 250, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od6_23 :
    m7bblo_10bba_odBoxOk 6
      ⟨250, 251, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od6_24 :
    m7bblo_10bba_odBoxOk 6
      ⟨251, 252, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od6_25 :
    m7bblo_10bba_odBoxOk 6
      ⟨126, 127, 16, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od6_26 :
    m7bblo_10bba_odBoxOk 6
      ⟨127, 128, 16, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od6_27 :
    m7bblo_10bba_odBoxOk 6
      ⟨128, 129, 16, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od6_28 :
    m7bblo_10bba_odBoxOk 6
      ⟨129, 130, 16, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od6_29 :
    m7bblo_10bba_odBoxOk 6
      ⟨130, 131, 16, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od6_30 :
    m7bblo_10bba_odBoxOk 6
      ⟨131, 132, 16, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od6_31 :
    m7bblo_10bba_odBoxOk 6
      ⟨132, 133, 16, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od6_32 :
    m7bblo_10bba_odBoxOk 6
      ⟨133, 135, 16, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od6_33 :
    m7bblo_10bba_odBoxOk 6
      ⟨135, 137, 16, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od6_34 :
    m7bblo_10bba_odBoxOk 6
      ⟨137, 139, 16, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od6_35 :
    m7bblo_10bba_odBoxOk 6
      ⟨139, 141, 16, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od6_36 :
    m7bblo_10bba_odBoxOk 6
      ⟨141, 143, 16, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od6_37 :
    m7bblo_10bba_odBoxOk 6
      ⟨143, 145, 16, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od6_38 :
    m7bblo_10bba_odBoxOk 6
      ⟨145, 147, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od6_39 :
    m7bblo_10bba_odBoxOk 6
      ⟨147, 149, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od6_40 :
    m7bblo_10bba_odBoxOk 6
      ⟨149, 151, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od6_41 :
    m7bblo_10bba_odBoxOk 6
      ⟨151, 153, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od6_42 :
    m7bblo_10bba_odBoxOk 6
      ⟨153, 155, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od6_43 :
    m7bblo_10bba_odBoxOk 6
      ⟨155, 157, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od6_44 :
    m7bblo_10bba_odBoxOk 6
      ⟨157, 159, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od6_45 :
    m7bblo_10bba_odBoxOk 6
      ⟨159, 161, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od6_46 :
    m7bblo_10bba_odBoxOk 6
      ⟨161, 163, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od6_47 :
    m7bblo_10bba_odBoxOk 6
      ⟨163, 165, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od6_48 :
    m7bblo_10bba_odBoxOk 6
      ⟨165, 167, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od6_49 :
    m7bblo_10bba_odBoxOk 6
      ⟨167, 169, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od6_50 :
    m7bblo_10bba_odBoxOk 6
      ⟨169, 171, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od6_51 :
    m7bblo_10bba_odBoxOk 6
      ⟨171, 173, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od6_52 :
    m7bblo_10bba_odBoxOk 6
      ⟨173, 175, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od6_53 :
    m7bblo_10bba_odBoxOk 6
      ⟨175, 177, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od6_54 :
    m7bblo_10bba_odBoxOk 6
      ⟨177, 179, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od6_55 :
    m7bblo_10bba_odBoxOk 6
      ⟨179, 181, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od6_56 :
    m7bblo_10bba_odBoxOk 6
      ⟨181, 183, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od6_57 :
    m7bblo_10bba_odBoxOk 6
      ⟨183, 185, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od6_58 :
    m7bblo_10bba_odBoxOk 6
      ⟨185, 187, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od6_59 :
    m7bblo_10bba_odBoxOk 6
      ⟨187, 189, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od6_60 :
    m7bblo_10bba_odBoxOk 6
      ⟨189, 191, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od6_61 :
    m7bblo_10bba_odBoxOk 6
      ⟨191, 193, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od6_62 :
    m7bblo_10bba_odBoxOk 6
      ⟨193, 195, 16, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od6_63 :
    m7bblo_10bba_odBoxOk 6
      ⟨195, 197, 16, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od6_64 :
    m7bblo_10bba_odBoxOk 6
      ⟨197, 199, 16, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od6_65 :
    m7bblo_10bba_odBoxOk 6
      ⟨199, 201, 16, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od6_66 :
    m7bblo_10bba_odBoxOk 6
      ⟨201, 203, 16, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od6_67 :
    m7bblo_10bba_odBoxOk 6
      ⟨203, 205, 16, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od6_68 :
    m7bblo_10bba_odBoxOk 6
      ⟨205, 207, 16, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od6_69 :
    m7bblo_10bba_odBoxOk 6
      ⟨207, 209, 16, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od6_70 :
    m7bblo_10bba_odBoxOk 6
      ⟨209, 211, 16, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od6_71 :
    m7bblo_10bba_odBoxOk 6
      ⟨211, 213, 16, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od6_72 :
    m7bblo_10bba_odBoxOk 6
      ⟨213, 215, 16, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od6_73 :
    m7bblo_10bba_odBoxOk 6
      ⟨215, 217, 16, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od6_74 :
    m7bblo_10bba_odBoxOk 6
      ⟨217, 219, 16, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od6_75 :
    m7bblo_10bba_odBoxOk 6
      ⟨219, 221, 16, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od6_76 :
    m7bblo_10bba_odBoxOk 6
      ⟨221, 225, 16, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od6_77 :
    m7bblo_10bba_odBoxOk 6
      ⟨225, 229, 16, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od6_78 :
    m7bblo_10bba_odBoxOk 6
      ⟨229, 233, 16, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od6_79 :
    m7bblo_10bba_odBoxOk 6
      ⟨233, 237, 16, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od6_80 :
    m7bblo_10bba_odBoxOk 6
      ⟨237, 241, 16, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od6_81 :
    m7bblo_10bba_odBoxOk 6
      ⟨241, 245, 16, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od6_82 :
    m7bblo_10bba_odBoxOk 6
      ⟨245, 249, 16, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od6_83 :
    m7bblo_10bba_odBoxOk 6
      ⟨249, 253, 16, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od6_84 :
    m7bblo_10bba_odBoxOk 6
      ⟨253, 257, 16, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od6_85 :
    m7bblo_10bba_odBoxOk 6
      ⟨257, 261, 16, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od6_86 :
    m7bblo_10bba_odBoxOk 6
      ⟨261, 269, 16, 32, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od6_87 :
    m7bblo_10bba_odBoxOk 6
      ⟨269, 277, 16, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od6_88 :
    m7bblo_10bba_odBoxOk 6
      ⟨277, 285, 16, 31, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od6_89 :
    m7bblo_10bba_odBoxOk 6
      ⟨285, 293, 16, 31, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od6_90 :
    m7bblo_10bba_odBoxOk 6
      ⟨293, 301, 16, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od6_91 :
    m7bblo_10bba_odBoxOk 6
      ⟨301, 309, 16, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od6_92 :
    m7bblo_10bba_odBoxOk 6
      ⟨309, 317, 16, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od6_93 :
    m7bblo_10bba_odBoxOk 6
      ⟨317, 325, 16, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od6_94 :
    m7bblo_10bba_odBoxOk 6
      ⟨325, 333, 16, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od6_95 :
    m7bblo_10bba_odBoxOk 6
      ⟨333, 341, 16, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od6_96 :
    m7bblo_10bba_odBoxOk 6
      ⟨341, 349, 16, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od6_97 :
    m7bblo_10bba_odBoxOk 6
      ⟨349, 365, 16, 27, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od6_98 :
    m7bblo_10bba_odBoxOk 6
      ⟨365, 381, 16, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od6_99 :
    m7bblo_10bba_odBoxOk 6
      ⟨381, 397, 16, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od6_100 :
    m7bblo_10bba_odBoxOk 6
      ⟨397, 413, 16, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od6_101 :
    m7bblo_10bba_odBoxOk 6
      ⟨413, 429, 16, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od6_102 :
    m7bblo_10bba_odBoxOk 6
      ⟨429, 445, 16, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od6_103 :
    m7bblo_10bba_odBoxOk 6
      ⟨445, 461, 16, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od6_104 :
    m7bblo_10bba_odBoxOk 6
      ⟨461, 477, 16, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od6_105 :
    m7bblo_10bba_odBoxOk 6
      ⟨477, 493, 16, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od6_106 :
    m7bblo_10bba_odBoxOk 6
      ⟨493, 509, 16, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od6_107 :
    m7bblo_10bba_odBoxOk 6
      ⟨509, 525, 16, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od6_108 :
    m7bblo_10bba_odBoxOk 6
      ⟨525, 557, 16, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od6_109 :
    m7bblo_10bba_odBoxOk 6
      ⟨557, 589, 16, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od6_110 :
    m7bblo_10bba_odBoxOk 6
      ⟨589, 621, 16, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od6_111 :
    m7bblo_10bba_odBoxOk 6
      ⟨621, 653, 16, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od6_112 :
    m7bblo_10bba_odBoxOk 6
      ⟨653, 685, 16, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od6_113 :
    m7bblo_10bba_odBoxOk 6
      ⟨685, 717, 16, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od6_114 :
    m7bblo_10bba_odBoxOk 6
      ⟨1434, 1485, 32, 4, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od6_115 :
    m7bblo_10bba_odBoxOk 6
      ⟨1485, 1536, 32, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od6_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bblo_10bba_pPos m7bblo_10bba_pNeg m7bblo_10bba_pPosCol m7bblo_10bba_pNegCol
      8228 8240 21630 21645 16000 6
      48 1
      189 16 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bblo_10bba_pPos m7bblo_10bba_pNeg m7bblo_10bba_pPosCol m7bblo_10bba_pNegCol
      8228 8240 21630 21645 16000 6
      48 1
      7 1 (m7bblo_10bba_od6_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od6_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od6_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od6_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od6_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od6_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od6_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od6_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od6_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od6_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od6_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od6_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od6_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od6_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od6_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od6_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od6_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od6_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od6_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od6_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od6_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od6_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od6_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od6_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od6_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od6_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od6_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od6_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od6_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od6_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od6_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od6_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od6_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od6_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od6_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od6_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od6_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od6_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od6_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od6_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od6_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od6_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od6_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od6_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od6_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od6_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od6_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od6_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od6_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od6_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od6_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od6_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od6_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od6_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od6_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od6_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od6_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od6_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od6_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od6_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od6_59 <|
  hr
private theorem m7bblo_10bba_od6_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bblo_10bba_pPos m7bblo_10bba_pNeg m7bblo_10bba_pPosCol m7bblo_10bba_pNegCol
      8228 8240 21630 21645 16000 6
      48 1
      189 16 m7bblo_10bba_od6_boxes_c1 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od6_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od6_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od6_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od6_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od6_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od6_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od6_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od6_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od6_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od6_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od6_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od6_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od6_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od6_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od6_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od6_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od6_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od6_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od6_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od6_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od6_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od6_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od6_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od6_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od6_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od6_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od6_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od6_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od6_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od6_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od6_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od6_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od6_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od6_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od6_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od6_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od6_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od6_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od6_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od6_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od6_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od6_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od6_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od6_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od6_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od6_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od6_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od6_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od6_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od6_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od6_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od6_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od6_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od6_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od6_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od6_115 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m7bblo_10bba_od6_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bblo_10bba_pPos m7bblo_10bba_pNeg m7bblo_10bba_pPosCol m7bblo_10bba_pNegCol
      8228 8240 21630 21645 16000 6
      48 1
      7 1 m7bblo_10bba_od6_boxes = true :=
  m7bblo_10bba_od6_ok_s0 <|
  m7bblo_10bba_od6_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
