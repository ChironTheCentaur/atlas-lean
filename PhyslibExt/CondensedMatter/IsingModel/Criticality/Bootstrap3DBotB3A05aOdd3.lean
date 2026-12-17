/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB3A05aCore

/-!
# Mixed Odd Chunk 3 for `[0.517,0.5184]x[1.23,1.233]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [3..3]` for `b3a_05a` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b3a_05a_od3_0 :
    b3a_05a_odBoxOk 3
      ⟨128, 129, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b3a_05a_od3_1 :
    b3a_05a_odBoxOk 3
      ⟨129, 131, 32, 44, 13, 4, true⟩ = true := by
  decide +kernel
private theorem b3a_05a_od3_2 :
    b3a_05a_odBoxOk 3
      ⟨131, 133, 32, 44, 12, 4, true⟩ = true := by
  decide +kernel
private theorem b3a_05a_od3_3 :
    b3a_05a_odBoxOk 3
      ⟨133, 135, 32, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b3a_05a_od3_4 :
    b3a_05a_odBoxOk 3
      ⟨135, 137, 32, 44, 13, 4, true⟩ = true := by
  decide +kernel
private theorem b3a_05a_od3_5 :
    b3a_05a_odBoxOk 3
      ⟨137, 138, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b3a_05a_od3_6 :
    b3a_05a_odBoxOk 3
      ⟨138, 139, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b3a_05a_od3_7 :
    b3a_05a_odBoxOk 3
      ⟨139, 140, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b3a_05a_od3_8 :
    b3a_05a_odBoxOk 3
      ⟨140, 141, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b3a_05a_od3_9 :
    b3a_05a_odBoxOk 3
      ⟨141, 142, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b3a_05a_od3_10 :
    b3a_05a_odBoxOk 3
      ⟨142, 143, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b3a_05a_od3_11 :
    b3a_05a_odBoxOk 3
      ⟨143, 144, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b3a_05a_od3_12 :
    b3a_05a_odBoxOk 3
      ⟨288, 289, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_05a_od3_13 :
    b3a_05a_odBoxOk 3
      ⟨289, 290, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_05a_od3_14 :
    b3a_05a_odBoxOk 3
      ⟨290, 291, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_05a_od3_15 :
    b3a_05a_odBoxOk 3
      ⟨291, 292, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_05a_od3_16 :
    b3a_05a_odBoxOk 3
      ⟨292, 293, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_05a_od3_17 :
    b3a_05a_odBoxOk 3
      ⟨293, 294, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_05a_od3_18 :
    b3a_05a_odBoxOk 3
      ⟨147, 148, 32, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_05a_od3_19 :
    b3a_05a_odBoxOk 3
      ⟨148, 149, 32, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_05a_od3_20 :
    b3a_05a_odBoxOk 3
      ⟨149, 150, 32, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_05a_od3_21 :
    b3a_05a_odBoxOk 3
      ⟨150, 151, 32, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_05a_od3_22 :
    b3a_05a_odBoxOk 3
      ⟨151, 152, 32, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_05a_od3_23 :
    b3a_05a_odBoxOk 3
      ⟨152, 153, 32, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_05a_od3_24 :
    b3a_05a_odBoxOk 3
      ⟨153, 154, 32, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_05a_od3_25 :
    b3a_05a_odBoxOk 3
      ⟨154, 155, 32, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_05a_od3_26 :
    b3a_05a_odBoxOk 3
      ⟨155, 157, 32, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_05a_od3_27 :
    b3a_05a_odBoxOk 3
      ⟨157, 159, 32, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_05a_od3_28 :
    b3a_05a_odBoxOk 3
      ⟨159, 161, 32, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_05a_od3_29 :
    b3a_05a_odBoxOk 3
      ⟨161, 163, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_05a_od3_30 :
    b3a_05a_odBoxOk 3
      ⟨163, 165, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_05a_od3_31 :
    b3a_05a_odBoxOk 3
      ⟨165, 167, 32, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_05a_od3_32 :
    b3a_05a_odBoxOk 3
      ⟨167, 169, 32, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_05a_od3_33 :
    b3a_05a_odBoxOk 3
      ⟨169, 171, 32, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_05a_od3_34 :
    b3a_05a_odBoxOk 3
      ⟨171, 173, 32, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_05a_od3_35 :
    b3a_05a_odBoxOk 3
      ⟨173, 177, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_05a_od3_36 :
    b3a_05a_odBoxOk 3
      ⟨177, 181, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_05a_od3_37 :
    b3a_05a_odBoxOk 3
      ⟨181, 185, 32, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_05a_od3_38 :
    b3a_05a_odBoxOk 3
      ⟨185, 189, 32, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_05a_od3_39 :
    b3a_05a_odBoxOk 3
      ⟨189, 193, 32, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_05a_od3_40 :
    b3a_05a_odBoxOk 3
      ⟨193, 197, 32, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_05a_od3_41 :
    b3a_05a_odBoxOk 3
      ⟨197, 201, 32, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_05a_od3_42 :
    b3a_05a_odBoxOk 3
      ⟨201, 205, 32, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_05a_od3_43 :
    b3a_05a_odBoxOk 3
      ⟨205, 209, 32, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_05a_od3_44 :
    b3a_05a_odBoxOk 3
      ⟨209, 213, 32, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_05a_od3_45 :
    b3a_05a_odBoxOk 3
      ⟨213, 217, 32, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_05a_od3_46 :
    b3a_05a_odBoxOk 3
      ⟨217, 221, 32, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_05a_od3_47 :
    b3a_05a_odBoxOk 3
      ⟨221, 225, 32, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_05a_od3_48 :
    b3a_05a_odBoxOk 3
      ⟨225, 229, 32, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_05a_od3_49 :
    b3a_05a_odBoxOk 3
      ⟨229, 233, 32, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_05a_od3_50 :
    b3a_05a_odBoxOk 3
      ⟨233, 237, 32, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_05a_od3_51 :
    b3a_05a_odBoxOk 3
      ⟨237, 241, 32, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_05a_od3_52 :
    b3a_05a_odBoxOk 3
      ⟨241, 245, 32, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_05a_od3_53 :
    b3a_05a_odBoxOk 3
      ⟨245, 249, 32, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_05a_od3_54 :
    b3a_05a_odBoxOk 3
      ⟨249, 253, 32, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_05a_od3_55 :
    b3a_05a_odBoxOk 3
      ⟨253, 257, 32, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_05a_od3_56 :
    b3a_05a_odBoxOk 3
      ⟨257, 261, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_05a_od3_57 :
    b3a_05a_odBoxOk 3
      ⟨261, 265, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_05a_od3_58 :
    b3a_05a_odBoxOk 3
      ⟨265, 269, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_05a_od3_59 :
    b3a_05a_odBoxOk 3
      ⟨269, 273, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_05a_od3_60 :
    b3a_05a_odBoxOk 3
      ⟨273, 277, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_05a_od3_61 :
    b3a_05a_odBoxOk 3
      ⟨277, 281, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_05a_od3_62 :
    b3a_05a_odBoxOk 3
      ⟨281, 285, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_05a_od3_63 :
    b3a_05a_odBoxOk 3
      ⟨285, 289, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_05a_od3_64 :
    b3a_05a_odBoxOk 3
      ⟨289, 293, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_05a_od3_65 :
    b3a_05a_odBoxOk 3
      ⟨293, 297, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_05a_od3_66 :
    b3a_05a_odBoxOk 3
      ⟨297, 301, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_05a_od3_67 :
    b3a_05a_odBoxOk 3
      ⟨301, 305, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_05a_od3_68 :
    b3a_05a_odBoxOk 3
      ⟨305, 309, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_05a_od3_69 :
    b3a_05a_odBoxOk 3
      ⟨309, 313, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_05a_od3_70 :
    b3a_05a_odBoxOk 3
      ⟨313, 317, 32, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_05a_od3_71 :
    b3a_05a_odBoxOk 3
      ⟨317, 321, 32, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_05a_od3_72 :
    b3a_05a_odBoxOk 3
      ⟨321, 325, 32, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_05a_od3_73 :
    b3a_05a_odBoxOk 3
      ⟨325, 333, 32, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_05a_od3_74 :
    b3a_05a_odBoxOk 3
      ⟨333, 341, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_05a_od3_75 :
    b3a_05a_odBoxOk 3
      ⟨341, 349, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_05a_od3_76 :
    b3a_05a_odBoxOk 3
      ⟨349, 357, 32, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_05a_od3_77 :
    b3a_05a_odBoxOk 3
      ⟨357, 365, 32, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_05a_od3_78 :
    b3a_05a_odBoxOk 3
      ⟨365, 373, 32, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_05a_od3_79 :
    b3a_05a_odBoxOk 3
      ⟨373, 381, 32, 37, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_05a_od3_80 :
    b3a_05a_odBoxOk 3
      ⟨381, 389, 32, 37, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_05a_od3_81 :
    b3a_05a_odBoxOk 3
      ⟨389, 397, 32, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_05a_od3_82 :
    b3a_05a_odBoxOk 3
      ⟨397, 405, 32, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_05a_od3_83 :
    b3a_05a_odBoxOk 3
      ⟨405, 413, 32, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_05a_od3_84 :
    b3a_05a_odBoxOk 3
      ⟨413, 429, 32, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_05a_od3_85 :
    b3a_05a_odBoxOk 3
      ⟨429, 445, 32, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_05a_od3_86 :
    b3a_05a_odBoxOk 3
      ⟨445, 461, 32, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_05a_od3_87 :
    b3a_05a_odBoxOk 3
      ⟨461, 477, 32, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_05a_od3_88 :
    b3a_05a_odBoxOk 3
      ⟨477, 493, 32, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_05a_od3_89 :
    b3a_05a_odBoxOk 3
      ⟨493, 509, 32, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_05a_od3_90 :
    b3a_05a_odBoxOk 3
      ⟨509, 525, 32, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_05a_od3_91 :
    b3a_05a_odBoxOk 3
      ⟨525, 541, 32, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_05a_od3_92 :
    b3a_05a_odBoxOk 3
      ⟨541, 557, 32, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_05a_od3_93 :
    b3a_05a_odBoxOk 3
      ⟨557, 573, 32, 31, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_05a_od3_94 :
    b3a_05a_odBoxOk 3
      ⟨573, 605, 32, 31, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_05a_od3_95 :
    b3a_05a_odBoxOk 3
      ⟨605, 637, 32, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_05a_od3_96 :
    b3a_05a_odBoxOk 3
      ⟨637, 669, 32, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_05a_od3_97 :
    b3a_05a_odBoxOk 3
      ⟨669, 701, 32, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_05a_od3_98 :
    b3a_05a_odBoxOk 3
      ⟨701, 733, 32, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_05a_od3_99 :
    b3a_05a_odBoxOk 3
      ⟨733, 765, 32, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_05a_od3_100 :
    b3a_05a_odBoxOk 3
      ⟨765, 797, 32, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_05a_od3_101 :
    b3a_05a_odBoxOk 3
      ⟨797, 829, 32, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_05a_od3_102 :
    b3a_05a_odBoxOk 3
      ⟨829, 861, 32, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_05a_od3_103 :
    b3a_05a_odBoxOk 3
      ⟨861, 893, 32, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_05a_od3_104 :
    b3a_05a_odBoxOk 3
      ⟨893, 925, 32, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_05a_od3_105 :
    b3a_05a_odBoxOk 3
      ⟨925, 989, 32, 20, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_05a_od3_106 :
    b3a_05a_odBoxOk 3
      ⟨989, 1053, 32, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_05a_od3_107 :
    b3a_05a_odBoxOk 3
      ⟨1053, 1117, 32, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_05a_od3_108 :
    b3a_05a_odBoxOk 3
      ⟨1117, 1181, 32, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_05a_od3_109 :
    b3a_05a_odBoxOk 3
      ⟨1181, 1245, 32, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_05a_od3_110 :
    b3a_05a_odBoxOk 3
      ⟨1245, 1309, 32, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_05a_od3_111 :
    b3a_05a_odBoxOk 3
      ⟨1309, 1373, 32, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_05a_od3_112 :
    b3a_05a_odBoxOk 3
      ⟨1373, 1437, 32, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_05a_od3_113 :
    b3a_05a_odBoxOk 3
      ⟨1437, 1536, 32, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_05a_od3_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3a_05a_pPos b3a_05a_pNeg b3a_05a_pPosCol b3a_05a_pNegCol
      2585 2592 6150 6165 5000 3
      48 1
      273 32 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3a_05a_pPos b3a_05a_pNeg b3a_05a_pPosCol b3a_05a_pNegCol
      2585 2592 6150 6165 5000 3
      48 1
      4 1 (b3a_05a_od3_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_05a_od3_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_05a_od3_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_05a_od3_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_05a_od3_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_05a_od3_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_05a_od3_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_05a_od3_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_05a_od3_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_05a_od3_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_05a_od3_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_05a_od3_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_05a_od3_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_05a_od3_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_05a_od3_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_05a_od3_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_05a_od3_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_05a_od3_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_05a_od3_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_05a_od3_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_05a_od3_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_05a_od3_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_05a_od3_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_05a_od3_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_05a_od3_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_05a_od3_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_05a_od3_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_05a_od3_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_05a_od3_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_05a_od3_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_05a_od3_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_05a_od3_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_05a_od3_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_05a_od3_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_05a_od3_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_05a_od3_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_05a_od3_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_05a_od3_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_05a_od3_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_05a_od3_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_05a_od3_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_05a_od3_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_05a_od3_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_05a_od3_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_05a_od3_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_05a_od3_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_05a_od3_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_05a_od3_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_05a_od3_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_05a_od3_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_05a_od3_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_05a_od3_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_05a_od3_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_05a_od3_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_05a_od3_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_05a_od3_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_05a_od3_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_05a_od3_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_05a_od3_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_05a_od3_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_05a_od3_59 <|
  hr
private theorem b3a_05a_od3_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3a_05a_pPos b3a_05a_pNeg b3a_05a_pPosCol b3a_05a_pNegCol
      2585 2592 6150 6165 5000 3
      48 1
      273 32 b3a_05a_od3_boxes_c1 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_05a_od3_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_05a_od3_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_05a_od3_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_05a_od3_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_05a_od3_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_05a_od3_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_05a_od3_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_05a_od3_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_05a_od3_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_05a_od3_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_05a_od3_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_05a_od3_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_05a_od3_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_05a_od3_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_05a_od3_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_05a_od3_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_05a_od3_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_05a_od3_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_05a_od3_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_05a_od3_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_05a_od3_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_05a_od3_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_05a_od3_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_05a_od3_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_05a_od3_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_05a_od3_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_05a_od3_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_05a_od3_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_05a_od3_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_05a_od3_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_05a_od3_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_05a_od3_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_05a_od3_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_05a_od3_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_05a_od3_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_05a_od3_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_05a_od3_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_05a_od3_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_05a_od3_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_05a_od3_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_05a_od3_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_05a_od3_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_05a_od3_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_05a_od3_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_05a_od3_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_05a_od3_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_05a_od3_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_05a_od3_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_05a_od3_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_05a_od3_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_05a_od3_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_05a_od3_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_05a_od3_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_05a_od3_113 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem b3a_05a_od3_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3a_05a_pPos b3a_05a_pNeg b3a_05a_pPosCol b3a_05a_pNegCol
      2585 2592 6150 6165 5000 3
      48 1
      4 1 b3a_05a_od3_boxes = true :=
  b3a_05a_od3_ok_s0 <|
  b3a_05a_od3_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
