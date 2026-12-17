/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB3A09bbabbCore

/-!
# Mixed Odd Chunk 3 for `[0.51735,0.5177]x[1.25925,1.26]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [3..3]` for `b3a_09bbabb` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b3a_09bbabb_od3_0 :
    b3a_09bbabb_odBoxOk 3
      ⟨128, 129, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od3_1 :
    b3a_09bbabb_odBoxOk 3
      ⟨129, 131, 32, 44, 14, 4, true⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od3_2 :
    b3a_09bbabb_odBoxOk 3
      ⟨131, 133, 32, 44, 13, 4, true⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od3_3 :
    b3a_09bbabb_odBoxOk 3
      ⟨133, 135, 32, 44, 16, 1, true⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od3_4 :
    b3a_09bbabb_odBoxOk 3
      ⟨135, 137, 32, 44, 14, 4, true⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od3_5 :
    b3a_09bbabb_odBoxOk 3
      ⟨137, 138, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od3_6 :
    b3a_09bbabb_odBoxOk 3
      ⟨138, 139, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od3_7 :
    b3a_09bbabb_odBoxOk 3
      ⟨139, 140, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od3_8 :
    b3a_09bbabb_odBoxOk 3
      ⟨140, 141, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od3_9 :
    b3a_09bbabb_odBoxOk 3
      ⟨141, 142, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od3_10 :
    b3a_09bbabb_odBoxOk 3
      ⟨142, 143, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od3_11 :
    b3a_09bbabb_odBoxOk 3
      ⟨143, 144, 32, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od3_12 :
    b3a_09bbabb_odBoxOk 3
      ⟨288, 289, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od3_13 :
    b3a_09bbabb_odBoxOk 3
      ⟨289, 290, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od3_14 :
    b3a_09bbabb_odBoxOk 3
      ⟨290, 291, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od3_15 :
    b3a_09bbabb_odBoxOk 3
      ⟨291, 292, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od3_16 :
    b3a_09bbabb_odBoxOk 3
      ⟨292, 293, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od3_17 :
    b3a_09bbabb_odBoxOk 3
      ⟨293, 294, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od3_18 :
    b3a_09bbabb_odBoxOk 3
      ⟨294, 295, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od3_19 :
    b3a_09bbabb_odBoxOk 3
      ⟨295, 296, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od3_20 :
    b3a_09bbabb_odBoxOk 3
      ⟨296, 297, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od3_21 :
    b3a_09bbabb_odBoxOk 3
      ⟨297, 298, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od3_22 :
    b3a_09bbabb_odBoxOk 3
      ⟨298, 299, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od3_23 :
    b3a_09bbabb_odBoxOk 3
      ⟨299, 301, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od3_24 :
    b3a_09bbabb_odBoxOk 3
      ⟨301, 303, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od3_25 :
    b3a_09bbabb_odBoxOk 3
      ⟨303, 305, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od3_26 :
    b3a_09bbabb_odBoxOk 3
      ⟨305, 307, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od3_27 :
    b3a_09bbabb_odBoxOk 3
      ⟨307, 309, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od3_28 :
    b3a_09bbabb_odBoxOk 3
      ⟨309, 311, 64, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od3_29 :
    b3a_09bbabb_odBoxOk 3
      ⟨311, 313, 64, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od3_30 :
    b3a_09bbabb_odBoxOk 3
      ⟨313, 317, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od3_31 :
    b3a_09bbabb_odBoxOk 3
      ⟨317, 321, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od3_32 :
    b3a_09bbabb_odBoxOk 3
      ⟨321, 325, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od3_33 :
    b3a_09bbabb_odBoxOk 3
      ⟨325, 329, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od3_34 :
    b3a_09bbabb_odBoxOk 3
      ⟨329, 333, 64, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od3_35 :
    b3a_09bbabb_odBoxOk 3
      ⟨333, 337, 64, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od3_36 :
    b3a_09bbabb_odBoxOk 3
      ⟨337, 341, 64, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od3_37 :
    b3a_09bbabb_odBoxOk 3
      ⟨341, 345, 64, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od3_38 :
    b3a_09bbabb_odBoxOk 3
      ⟨345, 349, 64, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od3_39 :
    b3a_09bbabb_odBoxOk 3
      ⟨349, 357, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od3_40 :
    b3a_09bbabb_odBoxOk 3
      ⟨357, 365, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od3_41 :
    b3a_09bbabb_odBoxOk 3
      ⟨365, 373, 64, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od3_42 :
    b3a_09bbabb_odBoxOk 3
      ⟨373, 381, 64, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od3_43 :
    b3a_09bbabb_odBoxOk 3
      ⟨381, 389, 64, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od3_44 :
    b3a_09bbabb_odBoxOk 3
      ⟨389, 397, 64, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od3_45 :
    b3a_09bbabb_odBoxOk 3
      ⟨397, 405, 64, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od3_46 :
    b3a_09bbabb_odBoxOk 3
      ⟨405, 413, 64, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od3_47 :
    b3a_09bbabb_odBoxOk 3
      ⟨413, 421, 64, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od3_48 :
    b3a_09bbabb_odBoxOk 3
      ⟨421, 429, 64, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od3_49 :
    b3a_09bbabb_odBoxOk 3
      ⟨429, 437, 64, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od3_50 :
    b3a_09bbabb_odBoxOk 3
      ⟨437, 445, 64, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od3_51 :
    b3a_09bbabb_odBoxOk 3
      ⟨445, 453, 64, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od3_52 :
    b3a_09bbabb_odBoxOk 3
      ⟨453, 461, 64, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od3_53 :
    b3a_09bbabb_odBoxOk 3
      ⟨461, 469, 64, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od3_54 :
    b3a_09bbabb_odBoxOk 3
      ⟨469, 477, 64, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od3_55 :
    b3a_09bbabb_odBoxOk 3
      ⟨477, 485, 64, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od3_56 :
    b3a_09bbabb_odBoxOk 3
      ⟨485, 493, 64, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od3_57 :
    b3a_09bbabb_odBoxOk 3
      ⟨493, 501, 64, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od3_58 :
    b3a_09bbabb_odBoxOk 3
      ⟨501, 509, 64, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od3_59 :
    b3a_09bbabb_odBoxOk 3
      ⟨509, 517, 64, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od3_60 :
    b3a_09bbabb_odBoxOk 3
      ⟨517, 525, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od3_61 :
    b3a_09bbabb_odBoxOk 3
      ⟨525, 533, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od3_62 :
    b3a_09bbabb_odBoxOk 3
      ⟨533, 541, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od3_63 :
    b3a_09bbabb_odBoxOk 3
      ⟨541, 549, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od3_64 :
    b3a_09bbabb_odBoxOk 3
      ⟨549, 557, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od3_65 :
    b3a_09bbabb_odBoxOk 3
      ⟨557, 565, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od3_66 :
    b3a_09bbabb_odBoxOk 3
      ⟨565, 573, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od3_67 :
    b3a_09bbabb_odBoxOk 3
      ⟨573, 581, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od3_68 :
    b3a_09bbabb_odBoxOk 3
      ⟨581, 589, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od3_69 :
    b3a_09bbabb_odBoxOk 3
      ⟨589, 597, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od3_70 :
    b3a_09bbabb_odBoxOk 3
      ⟨597, 605, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od3_71 :
    b3a_09bbabb_odBoxOk 3
      ⟨605, 613, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od3_72 :
    b3a_09bbabb_odBoxOk 3
      ⟨613, 621, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od3_73 :
    b3a_09bbabb_odBoxOk 3
      ⟨621, 629, 64, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od3_74 :
    b3a_09bbabb_odBoxOk 3
      ⟨629, 637, 64, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od3_75 :
    b3a_09bbabb_odBoxOk 3
      ⟨637, 645, 64, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od3_76 :
    b3a_09bbabb_odBoxOk 3
      ⟨645, 653, 64, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od3_77 :
    b3a_09bbabb_odBoxOk 3
      ⟨653, 669, 64, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od3_78 :
    b3a_09bbabb_odBoxOk 3
      ⟨669, 685, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od3_79 :
    b3a_09bbabb_odBoxOk 3
      ⟨685, 701, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od3_80 :
    b3a_09bbabb_odBoxOk 3
      ⟨701, 717, 64, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od3_81 :
    b3a_09bbabb_odBoxOk 3
      ⟨717, 733, 64, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od3_82 :
    b3a_09bbabb_odBoxOk 3
      ⟨733, 749, 64, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od3_83 :
    b3a_09bbabb_odBoxOk 3
      ⟨749, 765, 64, 37, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od3_84 :
    b3a_09bbabb_odBoxOk 3
      ⟨765, 781, 64, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od3_85 :
    b3a_09bbabb_odBoxOk 3
      ⟨781, 797, 64, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od3_86 :
    b3a_09bbabb_odBoxOk 3
      ⟨797, 813, 64, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od3_87 :
    b3a_09bbabb_odBoxOk 3
      ⟨813, 829, 64, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od3_88 :
    b3a_09bbabb_odBoxOk 3
      ⟨829, 861, 64, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od3_89 :
    b3a_09bbabb_odBoxOk 3
      ⟨861, 893, 64, 35, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od3_90 :
    b3a_09bbabb_odBoxOk 3
      ⟨893, 925, 64, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od3_91 :
    b3a_09bbabb_odBoxOk 3
      ⟨925, 957, 64, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od3_92 :
    b3a_09bbabb_odBoxOk 3
      ⟨957, 989, 64, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od3_93 :
    b3a_09bbabb_odBoxOk 3
      ⟨989, 1021, 64, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od3_94 :
    b3a_09bbabb_odBoxOk 3
      ⟨1021, 1053, 64, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od3_95 :
    b3a_09bbabb_odBoxOk 3
      ⟨1053, 1085, 64, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od3_96 :
    b3a_09bbabb_odBoxOk 3
      ⟨1085, 1117, 64, 32, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od3_97 :
    b3a_09bbabb_odBoxOk 3
      ⟨1117, 1149, 64, 31, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od3_98 :
    b3a_09bbabb_odBoxOk 3
      ⟨1149, 1213, 64, 31, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od3_99 :
    b3a_09bbabb_odBoxOk 3
      ⟨1213, 1277, 64, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od3_100 :
    b3a_09bbabb_odBoxOk 3
      ⟨1277, 1341, 64, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od3_101 :
    b3a_09bbabb_odBoxOk 3
      ⟨1341, 1405, 64, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od3_102 :
    b3a_09bbabb_odBoxOk 3
      ⟨1405, 1469, 64, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od3_103 :
    b3a_09bbabb_odBoxOk 3
      ⟨1469, 1533, 64, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od3_104 :
    b3a_09bbabb_odBoxOk 3
      ⟨1533, 1597, 64, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od3_105 :
    b3a_09bbabb_odBoxOk 3
      ⟨1597, 1661, 64, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od3_106 :
    b3a_09bbabb_odBoxOk 3
      ⟨1661, 1725, 64, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od3_107 :
    b3a_09bbabb_odBoxOk 3
      ⟨1725, 1789, 64, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od3_108 :
    b3a_09bbabb_odBoxOk 3
      ⟨1789, 1853, 64, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od3_109 :
    b3a_09bbabb_odBoxOk 3
      ⟨1853, 1981, 64, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od3_110 :
    b3a_09bbabb_odBoxOk 3
      ⟨1981, 2109, 64, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od3_111 :
    b3a_09bbabb_odBoxOk 3
      ⟨2109, 2237, 64, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od3_112 :
    b3a_09bbabb_odBoxOk 3
      ⟨2237, 2365, 64, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od3_113 :
    b3a_09bbabb_odBoxOk 3
      ⟨2365, 2493, 64, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od3_114 :
    b3a_09bbabb_odBoxOk 3
      ⟨2493, 2621, 64, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od3_115 :
    b3a_09bbabb_odBoxOk 3
      ⟨2621, 2749, 64, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od3_116 :
    b3a_09bbabb_odBoxOk 3
      ⟨2749, 2877, 64, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od3_117 :
    b3a_09bbabb_odBoxOk 3
      ⟨2877, 3072, 64, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od3_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3a_09bbabb_pPos b3a_09bbabb_pNeg b3a_09bbabb_pPosCol b3a_09bbabb_pNegCol
      10347 10354 25185 25200 20000 3
      48 1
      517 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3a_09bbabb_pPos b3a_09bbabb_pNeg b3a_09bbabb_pPosCol b3a_09bbabb_pNegCol
      10347 10354 25185 25200 20000 3
      48 1
      4 1 (b3a_09bbabb_od3_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od3_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od3_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od3_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od3_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od3_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od3_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od3_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od3_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od3_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od3_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od3_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od3_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od3_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od3_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od3_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od3_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od3_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od3_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od3_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od3_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od3_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od3_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od3_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od3_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od3_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od3_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od3_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od3_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od3_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od3_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od3_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od3_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od3_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od3_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od3_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od3_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od3_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od3_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od3_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od3_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od3_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od3_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od3_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od3_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od3_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od3_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od3_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od3_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od3_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od3_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od3_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od3_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od3_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od3_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od3_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od3_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od3_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od3_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od3_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od3_59 <|
  hr
private theorem b3a_09bbabb_od3_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3a_09bbabb_pPos b3a_09bbabb_pNeg b3a_09bbabb_pPosCol b3a_09bbabb_pNegCol
      10347 10354 25185 25200 20000 3
      48 1
      517 64 b3a_09bbabb_od3_boxes_c1 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od3_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od3_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od3_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od3_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od3_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od3_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od3_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od3_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od3_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od3_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od3_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od3_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od3_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od3_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od3_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od3_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od3_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od3_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od3_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od3_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od3_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od3_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od3_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od3_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od3_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od3_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od3_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od3_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od3_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od3_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od3_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od3_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od3_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od3_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od3_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od3_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od3_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od3_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od3_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od3_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od3_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od3_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od3_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od3_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od3_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od3_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od3_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od3_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od3_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od3_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od3_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od3_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od3_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od3_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od3_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od3_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od3_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od3_117 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem b3a_09bbabb_od3_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3a_09bbabb_pPos b3a_09bbabb_pNeg b3a_09bbabb_pPosCol b3a_09bbabb_pNegCol
      10347 10354 25185 25200 20000 3
      48 1
      4 1 b3a_09bbabb_od3_boxes = true :=
  b3a_09bbabb_od3_ok_s0 <|
  b3a_09bbabb_od3_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
