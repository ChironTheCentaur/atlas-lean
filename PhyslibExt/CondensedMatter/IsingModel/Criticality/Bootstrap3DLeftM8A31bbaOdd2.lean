/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM8A31bbaCore

/-!
# Mixed Odd Chunk 2 for `[0.516,0.5165]x[1.27875,1.28]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [2..2]` for `m8a_31bba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m8a_31bba_od2_0 :
    m8a_31bba_odBoxOk 2
      ⟨48, 49, 16, 45, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_31bba_od2_1 :
    m8a_31bba_odBoxOk 2
      ⟨49, 50, 16, 45, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_31bba_od2_2 :
    m8a_31bba_odBoxOk 2
      ⟨50, 51, 16, 45, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_31bba_od2_3 :
    m8a_31bba_odBoxOk 2
      ⟨102, 103, 32, 45, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_31bba_od2_4 :
    m8a_31bba_odBoxOk 2
      ⟨103, 104, 32, 45, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_31bba_od2_5 :
    m8a_31bba_odBoxOk 2
      ⟨104, 105, 32, 45, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_31bba_od2_6 :
    m8a_31bba_odBoxOk 2
      ⟨105, 106, 32, 45, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_31bba_od2_7 :
    m8a_31bba_odBoxOk 2
      ⟨106, 107, 32, 45, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_31bba_od2_8 :
    m8a_31bba_odBoxOk 2
      ⟨107, 108, 32, 45, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_31bba_od2_9 :
    m8a_31bba_odBoxOk 2
      ⟨108, 109, 32, 45, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_31bba_od2_10 :
    m8a_31bba_odBoxOk 2
      ⟨109, 110, 32, 45, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_31bba_od2_11 :
    m8a_31bba_odBoxOk 2
      ⟨110, 111, 32, 45, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_31bba_od2_12 :
    m8a_31bba_odBoxOk 2
      ⟨111, 112, 32, 45, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_31bba_od2_13 :
    m8a_31bba_odBoxOk 2
      ⟨224, 225, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31bba_od2_14 :
    m8a_31bba_odBoxOk 2
      ⟨225, 226, 64, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31bba_od2_15 :
    m8a_31bba_odBoxOk 2
      ⟨113, 114, 32, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31bba_od2_16 :
    m8a_31bba_odBoxOk 2
      ⟨114, 115, 32, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31bba_od2_17 :
    m8a_31bba_odBoxOk 2
      ⟨115, 116, 32, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31bba_od2_18 :
    m8a_31bba_odBoxOk 2
      ⟨116, 117, 32, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31bba_od2_19 :
    m8a_31bba_odBoxOk 2
      ⟨117, 118, 32, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31bba_od2_20 :
    m8a_31bba_odBoxOk 2
      ⟨118, 119, 32, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31bba_od2_21 :
    m8a_31bba_odBoxOk 2
      ⟨119, 120, 32, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31bba_od2_22 :
    m8a_31bba_odBoxOk 2
      ⟨120, 121, 32, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31bba_od2_23 :
    m8a_31bba_odBoxOk 2
      ⟨121, 122, 32, 45, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31bba_od2_24 :
    m8a_31bba_odBoxOk 2
      ⟨122, 123, 32, 45, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31bba_od2_25 :
    m8a_31bba_odBoxOk 2
      ⟨123, 125, 32, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31bba_od2_26 :
    m8a_31bba_odBoxOk 2
      ⟨125, 127, 32, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31bba_od2_27 :
    m8a_31bba_odBoxOk 2
      ⟨127, 129, 32, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31bba_od2_28 :
    m8a_31bba_odBoxOk 2
      ⟨129, 131, 32, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31bba_od2_29 :
    m8a_31bba_odBoxOk 2
      ⟨131, 133, 32, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31bba_od2_30 :
    m8a_31bba_odBoxOk 2
      ⟨133, 135, 32, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31bba_od2_31 :
    m8a_31bba_odBoxOk 2
      ⟨135, 137, 32, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31bba_od2_32 :
    m8a_31bba_odBoxOk 2
      ⟨137, 139, 32, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31bba_od2_33 :
    m8a_31bba_odBoxOk 2
      ⟨139, 141, 32, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31bba_od2_34 :
    m8a_31bba_odBoxOk 2
      ⟨141, 143, 32, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31bba_od2_35 :
    m8a_31bba_odBoxOk 2
      ⟨143, 145, 32, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31bba_od2_36 :
    m8a_31bba_odBoxOk 2
      ⟨145, 146, 32, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31bba_od2_37 :
    m8a_31bba_odBoxOk 2
      ⟨146, 147, 32, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31bba_od2_38 :
    m8a_31bba_odBoxOk 2
      ⟨147, 148, 32, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31bba_od2_39 :
    m8a_31bba_odBoxOk 2
      ⟨148, 149, 32, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31bba_od2_40 :
    m8a_31bba_odBoxOk 2
      ⟨149, 150, 32, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31bba_od2_41 :
    m8a_31bba_odBoxOk 2
      ⟨150, 151, 32, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31bba_od2_42 :
    m8a_31bba_odBoxOk 2
      ⟨151, 152, 32, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31bba_od2_43 :
    m8a_31bba_odBoxOk 2
      ⟨152, 153, 32, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31bba_od2_44 :
    m8a_31bba_odBoxOk 2
      ⟨153, 154, 32, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31bba_od2_45 :
    m8a_31bba_odBoxOk 2
      ⟨308, 309, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31bba_od2_46 :
    m8a_31bba_odBoxOk 2
      ⟨309, 310, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31bba_od2_47 :
    m8a_31bba_odBoxOk 2
      ⟨310, 311, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31bba_od2_48 :
    m8a_31bba_odBoxOk 2
      ⟨311, 312, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31bba_od2_49 :
    m8a_31bba_odBoxOk 2
      ⟨312, 313, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31bba_od2_50 :
    m8a_31bba_odBoxOk 2
      ⟨313, 314, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31bba_od2_51 :
    m8a_31bba_odBoxOk 2
      ⟨314, 315, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31bba_od2_52 :
    m8a_31bba_odBoxOk 2
      ⟨315, 316, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31bba_od2_53 :
    m8a_31bba_odBoxOk 2
      ⟨316, 317, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31bba_od2_54 :
    m8a_31bba_odBoxOk 2
      ⟨317, 318, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31bba_od2_55 :
    m8a_31bba_odBoxOk 2
      ⟨159, 160, 32, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31bba_od2_56 :
    m8a_31bba_odBoxOk 2
      ⟨160, 161, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31bba_od2_57 :
    m8a_31bba_odBoxOk 2
      ⟨161, 162, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31bba_od2_58 :
    m8a_31bba_odBoxOk 2
      ⟨162, 163, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31bba_od2_59 :
    m8a_31bba_odBoxOk 2
      ⟨163, 164, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31bba_od2_60 :
    m8a_31bba_odBoxOk 2
      ⟨164, 165, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31bba_od2_61 :
    m8a_31bba_odBoxOk 2
      ⟨165, 167, 32, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31bba_od2_62 :
    m8a_31bba_odBoxOk 2
      ⟨167, 169, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31bba_od2_63 :
    m8a_31bba_odBoxOk 2
      ⟨169, 171, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31bba_od2_64 :
    m8a_31bba_odBoxOk 2
      ⟨171, 173, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31bba_od2_65 :
    m8a_31bba_odBoxOk 2
      ⟨173, 175, 32, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31bba_od2_66 :
    m8a_31bba_odBoxOk 2
      ⟨175, 177, 32, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31bba_od2_67 :
    m8a_31bba_odBoxOk 2
      ⟨177, 179, 32, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31bba_od2_68 :
    m8a_31bba_odBoxOk 2
      ⟨179, 183, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31bba_od2_69 :
    m8a_31bba_odBoxOk 2
      ⟨183, 187, 32, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31bba_od2_70 :
    m8a_31bba_odBoxOk 2
      ⟨187, 191, 32, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31bba_od2_71 :
    m8a_31bba_odBoxOk 2
      ⟨191, 195, 32, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31bba_od2_72 :
    m8a_31bba_odBoxOk 2
      ⟨195, 199, 32, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31bba_od2_73 :
    m8a_31bba_odBoxOk 2
      ⟨199, 203, 32, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31bba_od2_74 :
    m8a_31bba_odBoxOk 2
      ⟨203, 207, 32, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31bba_od2_75 :
    m8a_31bba_odBoxOk 2
      ⟨207, 211, 32, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31bba_od2_76 :
    m8a_31bba_odBoxOk 2
      ⟨211, 219, 32, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31bba_od2_77 :
    m8a_31bba_odBoxOk 2
      ⟨219, 227, 32, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31bba_od2_78 :
    m8a_31bba_odBoxOk 2
      ⟨227, 235, 32, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31bba_od2_79 :
    m8a_31bba_odBoxOk 2
      ⟨235, 243, 32, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31bba_od2_80 :
    m8a_31bba_odBoxOk 2
      ⟨243, 251, 32, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31bba_od2_81 :
    m8a_31bba_odBoxOk 2
      ⟨251, 259, 32, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31bba_od2_82 :
    m8a_31bba_odBoxOk 2
      ⟨259, 267, 32, 40, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31bba_od2_83 :
    m8a_31bba_odBoxOk 2
      ⟨267, 275, 32, 40, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31bba_od2_84 :
    m8a_31bba_odBoxOk 2
      ⟨275, 283, 32, 40, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31bba_od2_85 :
    m8a_31bba_odBoxOk 2
      ⟨283, 299, 32, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31bba_od2_86 :
    m8a_31bba_odBoxOk 2
      ⟨299, 315, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31bba_od2_87 :
    m8a_31bba_odBoxOk 2
      ⟨315, 331, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31bba_od2_88 :
    m8a_31bba_odBoxOk 2
      ⟨331, 347, 32, 38, 9, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_31bba_od2_89 :
    m8a_31bba_odBoxOk 2
      ⟨347, 363, 32, 38, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_31bba_od2_90 :
    m8a_31bba_odBoxOk 2
      ⟨363, 379, 32, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_31bba_od2_91 :
    m8a_31bba_odBoxOk 2
      ⟨379, 395, 32, 37, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_31bba_od2_92 :
    m8a_31bba_odBoxOk 2
      ⟨395, 411, 32, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_31bba_od2_93 :
    m8a_31bba_odBoxOk 2
      ⟨411, 443, 32, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31bba_od2_94 :
    m8a_31bba_odBoxOk 2
      ⟨443, 475, 32, 35, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_31bba_od2_95 :
    m8a_31bba_odBoxOk 2
      ⟨475, 507, 32, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_31bba_od2_96 :
    m8a_31bba_odBoxOk 2
      ⟨507, 539, 32, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_31bba_od2_97 :
    m8a_31bba_odBoxOk 2
      ⟨539, 571, 32, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_31bba_od2_98 :
    m8a_31bba_odBoxOk 2
      ⟨571, 603, 32, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_31bba_od2_99 :
    m8a_31bba_odBoxOk 2
      ⟨603, 635, 32, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_31bba_od2_100 :
    m8a_31bba_odBoxOk 2
      ⟨635, 667, 32, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_31bba_od2_101 :
    m8a_31bba_odBoxOk 2
      ⟨667, 731, 32, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_31bba_od2_102 :
    m8a_31bba_odBoxOk 2
      ⟨731, 795, 32, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_31bba_od2_103 :
    m8a_31bba_odBoxOk 2
      ⟨795, 859, 32, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_31bba_od2_104 :
    m8a_31bba_odBoxOk 2
      ⟨859, 923, 32, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_31bba_od2_105 :
    m8a_31bba_odBoxOk 2
      ⟨923, 987, 32, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_31bba_od2_106 :
    m8a_31bba_odBoxOk 2
      ⟨987, 1051, 32, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_31bba_od2_107 :
    m8a_31bba_odBoxOk 2
      ⟨1051, 1115, 32, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_31bba_od2_108 :
    m8a_31bba_odBoxOk 2
      ⟨1115, 1243, 32, 14, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_31bba_od2_109 :
    m8a_31bba_odBoxOk 2
      ⟨1243, 1371, 32, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_31bba_od2_110 :
    m8a_31bba_odBoxOk 2
      ⟨1371, 1499, 32, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_31bba_od2_111 :
    m8a_31bba_odBoxOk 2
      ⟨1499, 1536, 32, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_31bba_od2_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8a_31bba_pPos m8a_31bba_pNeg m8a_31bba_pPosCol m8a_31bba_pNegCol
      2064 2066 5115 5120 4000 2
      48 1
      164 32 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8a_31bba_pPos m8a_31bba_pNeg m8a_31bba_pPosCol m8a_31bba_pNegCol
      2064 2066 5115 5120 4000 2
      48 1
      3 1 (m8a_31bba_od2_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_od2_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_od2_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_od2_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_od2_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_od2_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_od2_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_od2_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_od2_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_od2_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_od2_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_od2_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_od2_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_od2_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_od2_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_od2_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_od2_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_od2_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_od2_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_od2_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_od2_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_od2_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_od2_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_od2_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_od2_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_od2_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_od2_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_od2_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_od2_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_od2_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_od2_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_od2_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_od2_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_od2_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_od2_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_od2_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_od2_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_od2_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_od2_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_od2_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_od2_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_od2_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_od2_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_od2_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_od2_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_od2_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_od2_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_od2_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_od2_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_od2_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_od2_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_od2_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_od2_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_od2_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_od2_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_od2_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_od2_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_od2_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_od2_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_od2_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_od2_59 <|
  hr
private theorem m8a_31bba_od2_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8a_31bba_pPos m8a_31bba_pNeg m8a_31bba_pPosCol m8a_31bba_pNegCol
      2064 2066 5115 5120 4000 2
      48 1
      164 32 m8a_31bba_od2_boxes_c1 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_od2_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_od2_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_od2_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_od2_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_od2_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_od2_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_od2_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_od2_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_od2_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_od2_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_od2_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_od2_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_od2_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_od2_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_od2_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_od2_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_od2_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_od2_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_od2_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_od2_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_od2_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_od2_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_od2_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_od2_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_od2_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_od2_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_od2_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_od2_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_od2_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_od2_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_od2_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_od2_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_od2_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_od2_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_od2_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_od2_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_od2_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_od2_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_od2_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_od2_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_od2_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_od2_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_od2_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_od2_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_od2_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_od2_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_od2_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_od2_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_od2_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_od2_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_od2_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_od2_111 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m8a_31bba_od2_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8a_31bba_pPos m8a_31bba_pNeg m8a_31bba_pPosCol m8a_31bba_pNegCol
      2064 2066 5115 5120 4000 2
      48 1
      3 1 m8a_31bba_od2_boxes = true :=
  m8a_31bba_od2_ok_s0 <|
  m8a_31bba_od2_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
