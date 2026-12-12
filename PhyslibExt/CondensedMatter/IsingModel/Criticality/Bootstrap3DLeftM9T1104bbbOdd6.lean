/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T1104bbbCore

/-!
# Mixed Odd Chunk 6 for `[0.51675,0.517]x[1.40425,1.4045]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [6..6]` for `m9t11_04bbb` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9t11_04bbb_od6_0 :
    m9t11_04bbb_odBoxOk 6
      ⟨112, 113, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9t11_04bbb_od6_1 :
    m9t11_04bbb_odBoxOk 6
      ⟨113, 114, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9t11_04bbb_od6_2 :
    m9t11_04bbb_odBoxOk 6
      ⟨114, 115, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9t11_04bbb_od6_3 :
    m9t11_04bbb_odBoxOk 6
      ⟨115, 116, 16, 41, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9t11_04bbb_od6_4 :
    m9t11_04bbb_odBoxOk 6
      ⟨116, 117, 16, 41, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9t11_04bbb_od6_5 :
    m9t11_04bbb_odBoxOk 6
      ⟨117, 118, 16, 41, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m9t11_04bbb_od6_6 :
    m9t11_04bbb_odBoxOk 6
      ⟨236, 237, 32, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9t11_04bbb_od6_7 :
    m9t11_04bbb_odBoxOk 6
      ⟨237, 238, 32, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9t11_04bbb_od6_8 :
    m9t11_04bbb_odBoxOk 6
      ⟨238, 239, 32, 41, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9t11_04bbb_od6_9 :
    m9t11_04bbb_odBoxOk 6
      ⟨239, 240, 32, 41, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9t11_04bbb_od6_10 :
    m9t11_04bbb_odBoxOk 6
      ⟨240, 241, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbb_od6_11 :
    m9t11_04bbb_odBoxOk 6
      ⟨241, 242, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbb_od6_12 :
    m9t11_04bbb_odBoxOk 6
      ⟨242, 243, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbb_od6_13 :
    m9t11_04bbb_odBoxOk 6
      ⟨243, 244, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbb_od6_14 :
    m9t11_04bbb_odBoxOk 6
      ⟨244, 245, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbb_od6_15 :
    m9t11_04bbb_odBoxOk 6
      ⟨245, 246, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbb_od6_16 :
    m9t11_04bbb_odBoxOk 6
      ⟨246, 247, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbb_od6_17 :
    m9t11_04bbb_odBoxOk 6
      ⟨247, 248, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbb_od6_18 :
    m9t11_04bbb_odBoxOk 6
      ⟨248, 249, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbb_od6_19 :
    m9t11_04bbb_odBoxOk 6
      ⟨249, 250, 32, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbb_od6_20 :
    m9t11_04bbb_odBoxOk 6
      ⟨250, 251, 32, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbb_od6_21 :
    m9t11_04bbb_odBoxOk 6
      ⟨251, 252, 32, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbb_od6_22 :
    m9t11_04bbb_odBoxOk 6
      ⟨504, 505, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbb_od6_23 :
    m9t11_04bbb_odBoxOk 6
      ⟨505, 506, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbb_od6_24 :
    m9t11_04bbb_odBoxOk 6
      ⟨506, 507, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbb_od6_25 :
    m9t11_04bbb_odBoxOk 6
      ⟨507, 508, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbb_od6_26 :
    m9t11_04bbb_odBoxOk 6
      ⟨508, 509, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbb_od6_27 :
    m9t11_04bbb_odBoxOk 6
      ⟨509, 510, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbb_od6_28 :
    m9t11_04bbb_odBoxOk 6
      ⟨510, 511, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbb_od6_29 :
    m9t11_04bbb_odBoxOk 6
      ⟨511, 512, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbb_od6_30 :
    m9t11_04bbb_odBoxOk 6
      ⟨512, 513, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbb_od6_31 :
    m9t11_04bbb_odBoxOk 6
      ⟨513, 514, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbb_od6_32 :
    m9t11_04bbb_odBoxOk 6
      ⟨514, 515, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbb_od6_33 :
    m9t11_04bbb_odBoxOk 6
      ⟨515, 516, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbb_od6_34 :
    m9t11_04bbb_odBoxOk 6
      ⟨516, 517, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbb_od6_35 :
    m9t11_04bbb_odBoxOk 6
      ⟨517, 518, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbb_od6_36 :
    m9t11_04bbb_odBoxOk 6
      ⟨518, 519, 64, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbb_od6_37 :
    m9t11_04bbb_odBoxOk 6
      ⟨519, 520, 64, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbb_od6_38 :
    m9t11_04bbb_odBoxOk 6
      ⟨520, 521, 64, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbb_od6_39 :
    m9t11_04bbb_odBoxOk 6
      ⟨521, 522, 64, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbb_od6_40 :
    m9t11_04bbb_odBoxOk 6
      ⟨522, 523, 64, 40, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbb_od6_41 :
    m9t11_04bbb_odBoxOk 6
      ⟨523, 524, 64, 40, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbb_od6_42 :
    m9t11_04bbb_odBoxOk 6
      ⟨524, 525, 64, 40, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbb_od6_43 :
    m9t11_04bbb_odBoxOk 6
      ⟨525, 526, 64, 40, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbb_od6_44 :
    m9t11_04bbb_odBoxOk 6
      ⟨526, 527, 64, 40, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbb_od6_45 :
    m9t11_04bbb_odBoxOk 6
      ⟨527, 528, 64, 40, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbb_od6_46 :
    m9t11_04bbb_odBoxOk 6
      ⟨528, 529, 64, 40, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbb_od6_47 :
    m9t11_04bbb_odBoxOk 6
      ⟨529, 530, 64, 40, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbb_od6_48 :
    m9t11_04bbb_odBoxOk 6
      ⟨530, 531, 64, 40, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbb_od6_49 :
    m9t11_04bbb_odBoxOk 6
      ⟨531, 532, 64, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbb_od6_50 :
    m9t11_04bbb_odBoxOk 6
      ⟨532, 533, 64, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbb_od6_51 :
    m9t11_04bbb_odBoxOk 6
      ⟨533, 534, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbb_od6_52 :
    m9t11_04bbb_odBoxOk 6
      ⟨534, 535, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbb_od6_53 :
    m9t11_04bbb_odBoxOk 6
      ⟨535, 536, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbb_od6_54 :
    m9t11_04bbb_odBoxOk 6
      ⟨536, 537, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbb_od6_55 :
    m9t11_04bbb_odBoxOk 6
      ⟨537, 538, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbb_od6_56 :
    m9t11_04bbb_odBoxOk 6
      ⟨538, 539, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbb_od6_57 :
    m9t11_04bbb_odBoxOk 6
      ⟨539, 540, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbb_od6_58 :
    m9t11_04bbb_odBoxOk 6
      ⟨540, 541, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbb_od6_59 :
    m9t11_04bbb_odBoxOk 6
      ⟨541, 542, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbb_od6_60 :
    m9t11_04bbb_odBoxOk 6
      ⟨271, 272, 32, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbb_od6_61 :
    m9t11_04bbb_odBoxOk 6
      ⟨272, 273, 32, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbb_od6_62 :
    m9t11_04bbb_odBoxOk 6
      ⟨273, 274, 32, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbb_od6_63 :
    m9t11_04bbb_odBoxOk 6
      ⟨274, 275, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbb_od6_64 :
    m9t11_04bbb_odBoxOk 6
      ⟨275, 276, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbb_od6_65 :
    m9t11_04bbb_odBoxOk 6
      ⟨276, 277, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbb_od6_66 :
    m9t11_04bbb_odBoxOk 6
      ⟨277, 278, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbb_od6_67 :
    m9t11_04bbb_odBoxOk 6
      ⟨278, 279, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbb_od6_68 :
    m9t11_04bbb_odBoxOk 6
      ⟨279, 280, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbb_od6_69 :
    m9t11_04bbb_odBoxOk 6
      ⟨280, 281, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbb_od6_70 :
    m9t11_04bbb_odBoxOk 6
      ⟨281, 282, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbb_od6_71 :
    m9t11_04bbb_odBoxOk 6
      ⟨141, 142, 16, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbb_od6_72 :
    m9t11_04bbb_odBoxOk 6
      ⟨142, 143, 16, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbb_od6_73 :
    m9t11_04bbb_odBoxOk 6
      ⟨143, 144, 16, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbb_od6_74 :
    m9t11_04bbb_odBoxOk 6
      ⟨144, 145, 16, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbb_od6_75 :
    m9t11_04bbb_odBoxOk 6
      ⟨145, 146, 16, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbb_od6_76 :
    m9t11_04bbb_odBoxOk 6
      ⟨146, 147, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbb_od6_77 :
    m9t11_04bbb_odBoxOk 6
      ⟨147, 148, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbb_od6_78 :
    m9t11_04bbb_odBoxOk 6
      ⟨148, 149, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbb_od6_79 :
    m9t11_04bbb_odBoxOk 6
      ⟨149, 150, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbb_od6_80 :
    m9t11_04bbb_odBoxOk 6
      ⟨150, 151, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbb_od6_81 :
    m9t11_04bbb_odBoxOk 6
      ⟨151, 152, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbb_od6_82 :
    m9t11_04bbb_odBoxOk 6
      ⟨152, 153, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbb_od6_83 :
    m9t11_04bbb_odBoxOk 6
      ⟨153, 155, 16, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbb_od6_84 :
    m9t11_04bbb_odBoxOk 6
      ⟨155, 157, 16, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbb_od6_85 :
    m9t11_04bbb_odBoxOk 6
      ⟨157, 159, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbb_od6_86 :
    m9t11_04bbb_odBoxOk 6
      ⟨159, 161, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbb_od6_87 :
    m9t11_04bbb_odBoxOk 6
      ⟨161, 163, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbb_od6_88 :
    m9t11_04bbb_odBoxOk 6
      ⟨163, 165, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbb_od6_89 :
    m9t11_04bbb_odBoxOk 6
      ⟨165, 167, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbb_od6_90 :
    m9t11_04bbb_odBoxOk 6
      ⟨167, 169, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbb_od6_91 :
    m9t11_04bbb_odBoxOk 6
      ⟨169, 171, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbb_od6_92 :
    m9t11_04bbb_odBoxOk 6
      ⟨171, 173, 16, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbb_od6_93 :
    m9t11_04bbb_odBoxOk 6
      ⟨173, 175, 16, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbb_od6_94 :
    m9t11_04bbb_odBoxOk 6
      ⟨175, 177, 16, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbb_od6_95 :
    m9t11_04bbb_odBoxOk 6
      ⟨177, 181, 16, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbb_od6_96 :
    m9t11_04bbb_odBoxOk 6
      ⟨181, 185, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbb_od6_97 :
    m9t11_04bbb_odBoxOk 6
      ⟨185, 189, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbb_od6_98 :
    m9t11_04bbb_odBoxOk 6
      ⟨189, 193, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbb_od6_99 :
    m9t11_04bbb_odBoxOk 6
      ⟨193, 197, 16, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbb_od6_100 :
    m9t11_04bbb_odBoxOk 6
      ⟨197, 201, 16, 36, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbb_od6_101 :
    m9t11_04bbb_odBoxOk 6
      ⟨201, 205, 16, 36, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbb_od6_102 :
    m9t11_04bbb_odBoxOk 6
      ⟨205, 209, 16, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbb_od6_103 :
    m9t11_04bbb_odBoxOk 6
      ⟨209, 213, 16, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbb_od6_104 :
    m9t11_04bbb_odBoxOk 6
      ⟨213, 217, 16, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbb_od6_105 :
    m9t11_04bbb_odBoxOk 6
      ⟨217, 221, 16, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbb_od6_106 :
    m9t11_04bbb_odBoxOk 6
      ⟨221, 229, 16, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbb_od6_107 :
    m9t11_04bbb_odBoxOk 6
      ⟨229, 237, 16, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbb_od6_108 :
    m9t11_04bbb_odBoxOk 6
      ⟨237, 245, 16, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbb_od6_109 :
    m9t11_04bbb_odBoxOk 6
      ⟨245, 253, 16, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbb_od6_110 :
    m9t11_04bbb_odBoxOk 6
      ⟨253, 261, 16, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbb_od6_111 :
    m9t11_04bbb_odBoxOk 6
      ⟨261, 269, 16, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbb_od6_112 :
    m9t11_04bbb_odBoxOk 6
      ⟨269, 277, 16, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbb_od6_113 :
    m9t11_04bbb_odBoxOk 6
      ⟨277, 285, 16, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbb_od6_114 :
    m9t11_04bbb_odBoxOk 6
      ⟨285, 293, 16, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbb_od6_115 :
    m9t11_04bbb_odBoxOk 6
      ⟨293, 301, 16, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbb_od6_116 :
    m9t11_04bbb_odBoxOk 6
      ⟨301, 309, 16, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbb_od6_117 :
    m9t11_04bbb_odBoxOk 6
      ⟨309, 325, 16, 29, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbb_od6_118 :
    m9t11_04bbb_odBoxOk 6
      ⟨325, 341, 16, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbb_od6_119 :
    m9t11_04bbb_odBoxOk 6
      ⟨341, 357, 16, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbb_od6_120 :
    m9t11_04bbb_odBoxOk 6
      ⟨357, 373, 16, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbb_od6_121 :
    m9t11_04bbb_odBoxOk 6
      ⟨373, 389, 16, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbb_od6_122 :
    m9t11_04bbb_odBoxOk 6
      ⟨389, 405, 16, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbb_od6_123 :
    m9t11_04bbb_odBoxOk 6
      ⟨405, 421, 16, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbb_od6_124 :
    m9t11_04bbb_odBoxOk 6
      ⟨421, 437, 16, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbb_od6_125 :
    m9t11_04bbb_odBoxOk 6
      ⟨437, 453, 16, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbb_od6_126 :
    m9t11_04bbb_odBoxOk 6
      ⟨453, 469, 16, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbb_od6_127 :
    m9t11_04bbb_odBoxOk 6
      ⟨469, 501, 16, 19, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbb_od6_128 :
    m9t11_04bbb_odBoxOk 6
      ⟨501, 533, 16, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbb_od6_129 :
    m9t11_04bbb_odBoxOk 6
      ⟨533, 565, 16, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbb_od6_130 :
    m9t11_04bbb_odBoxOk 6
      ⟨565, 597, 16, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbb_od6_131 :
    m9t11_04bbb_odBoxOk 6
      ⟨597, 629, 16, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbb_od6_132 :
    m9t11_04bbb_odBoxOk 6
      ⟨629, 661, 16, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbb_od6_133 :
    m9t11_04bbb_odBoxOk 6
      ⟨661, 693, 16, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbb_od6_134 :
    m9t11_04bbb_odBoxOk 6
      ⟨693, 725, 16, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbb_od6_135 :
    m9t11_04bbb_odBoxOk 6
      ⟨725, 768, 16, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbb_od6_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t11_04bbb_pPos m9t11_04bbb_pNeg m9t11_04bbb_pPosCol m9t11_04bbb_pNegCol
      2067 2068 5617 5618 4000 6
      48 1
      542 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t11_04bbb_pPos m9t11_04bbb_pNeg m9t11_04bbb_pPosCol m9t11_04bbb_pNegCol
      2067 2068 5617 5618 4000 6
      48 1
      7 1 (m9t11_04bbb_od6_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbb_od6_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbb_od6_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbb_od6_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbb_od6_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbb_od6_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbb_od6_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbb_od6_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbb_od6_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbb_od6_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbb_od6_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbb_od6_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbb_od6_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbb_od6_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbb_od6_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbb_od6_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbb_od6_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbb_od6_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbb_od6_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbb_od6_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbb_od6_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbb_od6_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbb_od6_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbb_od6_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbb_od6_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbb_od6_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbb_od6_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbb_od6_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbb_od6_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbb_od6_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbb_od6_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbb_od6_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbb_od6_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbb_od6_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbb_od6_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbb_od6_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbb_od6_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbb_od6_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbb_od6_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbb_od6_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbb_od6_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbb_od6_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbb_od6_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbb_od6_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbb_od6_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbb_od6_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbb_od6_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbb_od6_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbb_od6_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbb_od6_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbb_od6_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbb_od6_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbb_od6_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbb_od6_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbb_od6_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbb_od6_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbb_od6_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbb_od6_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbb_od6_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbb_od6_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbb_od6_59 <|
  hr
private theorem m9t11_04bbb_od6_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t11_04bbb_pPos m9t11_04bbb_pNeg m9t11_04bbb_pPosCol m9t11_04bbb_pNegCol
      2067 2068 5617 5618 4000 6
      48 1
      357 16 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t11_04bbb_pPos m9t11_04bbb_pNeg m9t11_04bbb_pPosCol m9t11_04bbb_pNegCol
      2067 2068 5617 5618 4000 6
      48 1
      542 64 (m9t11_04bbb_od6_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbb_od6_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbb_od6_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbb_od6_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbb_od6_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbb_od6_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbb_od6_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbb_od6_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbb_od6_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbb_od6_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbb_od6_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbb_od6_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbb_od6_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbb_od6_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbb_od6_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbb_od6_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbb_od6_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbb_od6_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbb_od6_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbb_od6_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbb_od6_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbb_od6_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbb_od6_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbb_od6_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbb_od6_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbb_od6_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbb_od6_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbb_od6_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbb_od6_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbb_od6_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbb_od6_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbb_od6_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbb_od6_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbb_od6_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbb_od6_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbb_od6_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbb_od6_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbb_od6_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbb_od6_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbb_od6_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbb_od6_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbb_od6_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbb_od6_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbb_od6_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbb_od6_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbb_od6_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbb_od6_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbb_od6_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbb_od6_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbb_od6_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbb_od6_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbb_od6_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbb_od6_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbb_od6_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbb_od6_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbb_od6_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbb_od6_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbb_od6_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbb_od6_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbb_od6_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbb_od6_119 <|
  hr
private theorem m9t11_04bbb_od6_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t11_04bbb_pPos m9t11_04bbb_pNeg m9t11_04bbb_pPosCol m9t11_04bbb_pNegCol
      2067 2068 5617 5618 4000 6
      48 1
      357 16 m9t11_04bbb_od6_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbb_od6_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbb_od6_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbb_od6_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbb_od6_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbb_od6_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbb_od6_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbb_od6_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbb_od6_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbb_od6_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbb_od6_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbb_od6_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbb_od6_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbb_od6_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbb_od6_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbb_od6_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbb_od6_135 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m9t11_04bbb_od6_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t11_04bbb_pPos m9t11_04bbb_pNeg m9t11_04bbb_pPosCol m9t11_04bbb_pNegCol
      2067 2068 5617 5618 4000 6
      48 1
      7 1 m9t11_04bbb_od6_boxes = true :=
  m9t11_04bbb_od6_ok_s0 <|
  m9t11_04bbb_od6_ok_s1 <|
  m9t11_04bbb_od6_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
