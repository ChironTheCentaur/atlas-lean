/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB3B09bbbbaCore

/-!
# Mixed Odd Chunk 5 for `[0.5177,0.51805]x[1.31925,1.32]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [5..5]` for `b3b_09bbbba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b3b_09bbbba_od5_0 :
    b3b_09bbbba_odBoxOk 5
      ⟨96, 97, 16, 42, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od5_1 :
    b3b_09bbbba_odBoxOk 5
      ⟨97, 98, 16, 42, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od5_2 :
    b3b_09bbbba_odBoxOk 5
      ⟨98, 99, 16, 42, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od5_3 :
    b3b_09bbbba_odBoxOk 5
      ⟨99, 100, 16, 42, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od5_4 :
    b3b_09bbbba_odBoxOk 5
      ⟨100, 101, 16, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od5_5 :
    b3b_09bbbba_odBoxOk 5
      ⟨202, 203, 32, 42, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od5_6 :
    b3b_09bbbba_odBoxOk 5
      ⟨203, 204, 32, 42, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od5_7 :
    b3b_09bbbba_odBoxOk 5
      ⟨204, 205, 32, 42, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od5_8 :
    b3b_09bbbba_odBoxOk 5
      ⟨205, 206, 32, 42, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od5_9 :
    b3b_09bbbba_odBoxOk 5
      ⟨206, 207, 32, 42, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od5_10 :
    b3b_09bbbba_odBoxOk 5
      ⟨207, 208, 32, 42, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od5_11 :
    b3b_09bbbba_odBoxOk 5
      ⟨208, 209, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od5_12 :
    b3b_09bbbba_odBoxOk 5
      ⟨209, 210, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od5_13 :
    b3b_09bbbba_odBoxOk 5
      ⟨210, 211, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od5_14 :
    b3b_09bbbba_odBoxOk 5
      ⟨211, 212, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od5_15 :
    b3b_09bbbba_odBoxOk 5
      ⟨212, 213, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od5_16 :
    b3b_09bbbba_odBoxOk 5
      ⟨213, 214, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od5_17 :
    b3b_09bbbba_odBoxOk 5
      ⟨107, 108, 16, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od5_18 :
    b3b_09bbbba_odBoxOk 5
      ⟨108, 109, 16, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od5_19 :
    b3b_09bbbba_odBoxOk 5
      ⟨109, 110, 16, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od5_20 :
    b3b_09bbbba_odBoxOk 5
      ⟨110, 111, 16, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od5_21 :
    b3b_09bbbba_odBoxOk 5
      ⟨111, 112, 16, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od5_22 :
    b3b_09bbbba_odBoxOk 5
      ⟨112, 113, 16, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od5_23 :
    b3b_09bbbba_odBoxOk 5
      ⟨113, 114, 16, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od5_24 :
    b3b_09bbbba_odBoxOk 5
      ⟨114, 115, 16, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od5_25 :
    b3b_09bbbba_odBoxOk 5
      ⟨115, 116, 16, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od5_26 :
    b3b_09bbbba_odBoxOk 5
      ⟨116, 117, 16, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od5_27 :
    b3b_09bbbba_odBoxOk 5
      ⟨117, 118, 16, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od5_28 :
    b3b_09bbbba_odBoxOk 5
      ⟨118, 119, 16, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od5_29 :
    b3b_09bbbba_odBoxOk 5
      ⟨119, 120, 16, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od5_30 :
    b3b_09bbbba_odBoxOk 5
      ⟨120, 121, 16, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od5_31 :
    b3b_09bbbba_odBoxOk 5
      ⟨121, 122, 16, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od5_32 :
    b3b_09bbbba_odBoxOk 5
      ⟨122, 123, 16, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od5_33 :
    b3b_09bbbba_odBoxOk 5
      ⟨123, 124, 16, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od5_34 :
    b3b_09bbbba_odBoxOk 5
      ⟨124, 125, 16, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od5_35 :
    b3b_09bbbba_odBoxOk 5
      ⟨125, 126, 16, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od5_36 :
    b3b_09bbbba_odBoxOk 5
      ⟨126, 127, 16, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od5_37 :
    b3b_09bbbba_odBoxOk 5
      ⟨127, 128, 16, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od5_38 :
    b3b_09bbbba_odBoxOk 5
      ⟨128, 129, 16, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od5_39 :
    b3b_09bbbba_odBoxOk 5
      ⟨129, 130, 16, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od5_40 :
    b3b_09bbbba_odBoxOk 5
      ⟨130, 131, 16, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od5_41 :
    b3b_09bbbba_odBoxOk 5
      ⟨131, 132, 16, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od5_42 :
    b3b_09bbbba_odBoxOk 5
      ⟨132, 133, 16, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od5_43 :
    b3b_09bbbba_odBoxOk 5
      ⟨133, 134, 16, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od5_44 :
    b3b_09bbbba_odBoxOk 5
      ⟨134, 135, 16, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od5_45 :
    b3b_09bbbba_odBoxOk 5
      ⟨135, 136, 16, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od5_46 :
    b3b_09bbbba_odBoxOk 5
      ⟨136, 137, 16, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od5_47 :
    b3b_09bbbba_odBoxOk 5
      ⟨137, 138, 16, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od5_48 :
    b3b_09bbbba_odBoxOk 5
      ⟨138, 139, 16, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od5_49 :
    b3b_09bbbba_odBoxOk 5
      ⟨139, 140, 16, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od5_50 :
    b3b_09bbbba_odBoxOk 5
      ⟨140, 141, 16, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od5_51 :
    b3b_09bbbba_odBoxOk 5
      ⟨141, 142, 16, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od5_52 :
    b3b_09bbbba_odBoxOk 5
      ⟨142, 143, 16, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od5_53 :
    b3b_09bbbba_odBoxOk 5
      ⟨143, 144, 16, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od5_54 :
    b3b_09bbbba_odBoxOk 5
      ⟨144, 145, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od5_55 :
    b3b_09bbbba_odBoxOk 5
      ⟨145, 146, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od5_56 :
    b3b_09bbbba_odBoxOk 5
      ⟨146, 147, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od5_57 :
    b3b_09bbbba_odBoxOk 5
      ⟨147, 148, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od5_58 :
    b3b_09bbbba_odBoxOk 5
      ⟨148, 149, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od5_59 :
    b3b_09bbbba_odBoxOk 5
      ⟨149, 151, 16, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od5_60 :
    b3b_09bbbba_odBoxOk 5
      ⟨151, 153, 16, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od5_61 :
    b3b_09bbbba_odBoxOk 5
      ⟨153, 155, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od5_62 :
    b3b_09bbbba_odBoxOk 5
      ⟨155, 157, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od5_63 :
    b3b_09bbbba_odBoxOk 5
      ⟨157, 159, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od5_64 :
    b3b_09bbbba_odBoxOk 5
      ⟨159, 161, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od5_65 :
    b3b_09bbbba_odBoxOk 5
      ⟨161, 163, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od5_66 :
    b3b_09bbbba_odBoxOk 5
      ⟨163, 165, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od5_67 :
    b3b_09bbbba_odBoxOk 5
      ⟨165, 167, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od5_68 :
    b3b_09bbbba_odBoxOk 5
      ⟨167, 169, 16, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od5_69 :
    b3b_09bbbba_odBoxOk 5
      ⟨169, 171, 16, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od5_70 :
    b3b_09bbbba_odBoxOk 5
      ⟨171, 173, 16, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od5_71 :
    b3b_09bbbba_odBoxOk 5
      ⟨173, 175, 16, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od5_72 :
    b3b_09bbbba_odBoxOk 5
      ⟨175, 177, 16, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od5_73 :
    b3b_09bbbba_odBoxOk 5
      ⟨177, 181, 16, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od5_74 :
    b3b_09bbbba_odBoxOk 5
      ⟨181, 185, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od5_75 :
    b3b_09bbbba_odBoxOk 5
      ⟨185, 189, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od5_76 :
    b3b_09bbbba_odBoxOk 5
      ⟨189, 193, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od5_77 :
    b3b_09bbbba_odBoxOk 5
      ⟨193, 197, 16, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od5_78 :
    b3b_09bbbba_odBoxOk 5
      ⟨197, 201, 16, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od5_79 :
    b3b_09bbbba_odBoxOk 5
      ⟨201, 205, 16, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od5_80 :
    b3b_09bbbba_odBoxOk 5
      ⟨205, 209, 16, 36, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od5_81 :
    b3b_09bbbba_odBoxOk 5
      ⟨209, 213, 16, 35, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od5_82 :
    b3b_09bbbba_odBoxOk 5
      ⟨213, 217, 16, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od5_83 :
    b3b_09bbbba_odBoxOk 5
      ⟨217, 221, 16, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od5_84 :
    b3b_09bbbba_odBoxOk 5
      ⟨221, 225, 16, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od5_85 :
    b3b_09bbbba_odBoxOk 5
      ⟨225, 229, 16, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od5_86 :
    b3b_09bbbba_odBoxOk 5
      ⟨229, 237, 16, 34, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od5_87 :
    b3b_09bbbba_odBoxOk 5
      ⟨237, 245, 16, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od5_88 :
    b3b_09bbbba_odBoxOk 5
      ⟨245, 253, 16, 33, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od5_89 :
    b3b_09bbbba_odBoxOk 5
      ⟨253, 261, 16, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od5_90 :
    b3b_09bbbba_odBoxOk 5
      ⟨261, 269, 16, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od5_91 :
    b3b_09bbbba_odBoxOk 5
      ⟨269, 277, 16, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od5_92 :
    b3b_09bbbba_odBoxOk 5
      ⟨277, 285, 16, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od5_93 :
    b3b_09bbbba_odBoxOk 5
      ⟨285, 293, 16, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od5_94 :
    b3b_09bbbba_odBoxOk 5
      ⟨293, 301, 16, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od5_95 :
    b3b_09bbbba_odBoxOk 5
      ⟨301, 309, 16, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od5_96 :
    b3b_09bbbba_odBoxOk 5
      ⟨309, 317, 16, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od5_97 :
    b3b_09bbbba_odBoxOk 5
      ⟨317, 325, 16, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od5_98 :
    b3b_09bbbba_odBoxOk 5
      ⟨325, 333, 16, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od5_99 :
    b3b_09bbbba_odBoxOk 5
      ⟨333, 349, 16, 28, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od5_100 :
    b3b_09bbbba_odBoxOk 5
      ⟨349, 365, 16, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od5_101 :
    b3b_09bbbba_odBoxOk 5
      ⟨365, 381, 16, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od5_102 :
    b3b_09bbbba_odBoxOk 5
      ⟨381, 397, 16, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od5_103 :
    b3b_09bbbba_odBoxOk 5
      ⟨397, 413, 16, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od5_104 :
    b3b_09bbbba_odBoxOk 5
      ⟨413, 429, 16, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od5_105 :
    b3b_09bbbba_odBoxOk 5
      ⟨429, 445, 16, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od5_106 :
    b3b_09bbbba_odBoxOk 5
      ⟨445, 461, 16, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od5_107 :
    b3b_09bbbba_odBoxOk 5
      ⟨461, 477, 16, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od5_108 :
    b3b_09bbbba_odBoxOk 5
      ⟨477, 493, 16, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od5_109 :
    b3b_09bbbba_odBoxOk 5
      ⟨493, 509, 16, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od5_110 :
    b3b_09bbbba_odBoxOk 5
      ⟨509, 525, 16, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od5_111 :
    b3b_09bbbba_odBoxOk 5
      ⟨525, 541, 16, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od5_112 :
    b3b_09bbbba_odBoxOk 5
      ⟨541, 573, 16, 15, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od5_113 :
    b3b_09bbbba_odBoxOk 5
      ⟨573, 605, 16, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od5_114 :
    b3b_09bbbba_odBoxOk 5
      ⟨605, 637, 16, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od5_115 :
    b3b_09bbbba_odBoxOk 5
      ⟨637, 669, 16, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od5_116 :
    b3b_09bbbba_odBoxOk 5
      ⟨669, 701, 16, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od5_117 :
    b3b_09bbbba_odBoxOk 5
      ⟨701, 733, 16, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od5_118 :
    b3b_09bbbba_odBoxOk 5
      ⟨733, 768, 16, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od5_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3b_09bbbba_pPos b3b_09bbbba_pNeg b3b_09bbbba_pPosCol b3b_09bbbba_pNegCol
      10354 10361 26385 26400 20000 5
      48 1
      151 16 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3b_09bbbba_pPos b3b_09bbbba_pNeg b3b_09bbbba_pPosCol b3b_09bbbba_pNegCol
      10354 10361 26385 26400 20000 5
      48 1
      6 1 (b3b_09bbbba_od5_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od5_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od5_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od5_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od5_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od5_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od5_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od5_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od5_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od5_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od5_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od5_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od5_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od5_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od5_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od5_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od5_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od5_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od5_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od5_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od5_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od5_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od5_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od5_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od5_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od5_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od5_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od5_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od5_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od5_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od5_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od5_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od5_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od5_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od5_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od5_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od5_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od5_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od5_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od5_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od5_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od5_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od5_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od5_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od5_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od5_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od5_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od5_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od5_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od5_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od5_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od5_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od5_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od5_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od5_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od5_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od5_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od5_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od5_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od5_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od5_59 <|
  hr
private theorem b3b_09bbbba_od5_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3b_09bbbba_pPos b3b_09bbbba_pNeg b3b_09bbbba_pPosCol b3b_09bbbba_pNegCol
      10354 10361 26385 26400 20000 5
      48 1
      151 16 b3b_09bbbba_od5_boxes_c1 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od5_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od5_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od5_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od5_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od5_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od5_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od5_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od5_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od5_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od5_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od5_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od5_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od5_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od5_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od5_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od5_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od5_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od5_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od5_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od5_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od5_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od5_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od5_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od5_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od5_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od5_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od5_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od5_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od5_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od5_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od5_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od5_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od5_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od5_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od5_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od5_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od5_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od5_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od5_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od5_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od5_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od5_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od5_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od5_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od5_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od5_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od5_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od5_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od5_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od5_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od5_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od5_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od5_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od5_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od5_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od5_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od5_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od5_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od5_118 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem b3b_09bbbba_od5_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3b_09bbbba_pPos b3b_09bbbba_pNeg b3b_09bbbba_pPosCol b3b_09bbbba_pNegCol
      10354 10361 26385 26400 20000 5
      48 1
      6 1 b3b_09bbbba_od5_boxes = true :=
  b3b_09bbbba_od5_ok_s0 <|
  b3b_09bbbba_od5_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
