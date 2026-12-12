/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB410aaCore

/-!
# Mixed Odd Chunk 3 for `[0.517,0.5177]x[1.37,1.3725]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [3..3]` for `b4_10aa` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b4_10aa_od3_0 :
    b4_10aa_odBoxOk 3
      ⟨128, 129, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b4_10aa_od3_1 :
    b4_10aa_odBoxOk 3
      ⟨129, 130, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b4_10aa_od3_2 :
    b4_10aa_odBoxOk 3
      ⟨130, 131, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b4_10aa_od3_3 :
    b4_10aa_odBoxOk 3
      ⟨131, 132, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b4_10aa_od3_4 :
    b4_10aa_odBoxOk 3
      ⟨132, 133, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b4_10aa_od3_5 :
    b4_10aa_odBoxOk 3
      ⟨133, 134, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b4_10aa_od3_6 :
    b4_10aa_odBoxOk 3
      ⟨134, 135, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b4_10aa_od3_7 :
    b4_10aa_odBoxOk 3
      ⟨135, 136, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b4_10aa_od3_8 :
    b4_10aa_odBoxOk 3
      ⟨136, 137, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b4_10aa_od3_9 :
    b4_10aa_odBoxOk 3
      ⟨137, 138, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b4_10aa_od3_10 :
    b4_10aa_odBoxOk 3
      ⟨138, 139, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b4_10aa_od3_11 :
    b4_10aa_odBoxOk 3
      ⟨139, 140, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b4_10aa_od3_12 :
    b4_10aa_odBoxOk 3
      ⟨140, 141, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b4_10aa_od3_13 :
    b4_10aa_odBoxOk 3
      ⟨141, 142, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b4_10aa_od3_14 :
    b4_10aa_odBoxOk 3
      ⟨142, 143, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b4_10aa_od3_15 :
    b4_10aa_odBoxOk 3
      ⟨143, 144, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b4_10aa_od3_16 :
    b4_10aa_odBoxOk 3
      ⟨288, 289, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10aa_od3_17 :
    b4_10aa_odBoxOk 3
      ⟨289, 290, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10aa_od3_18 :
    b4_10aa_odBoxOk 3
      ⟨290, 291, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10aa_od3_19 :
    b4_10aa_odBoxOk 3
      ⟨291, 292, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10aa_od3_20 :
    b4_10aa_odBoxOk 3
      ⟨292, 293, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10aa_od3_21 :
    b4_10aa_odBoxOk 3
      ⟨293, 294, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10aa_od3_22 :
    b4_10aa_odBoxOk 3
      ⟨294, 295, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10aa_od3_23 :
    b4_10aa_odBoxOk 3
      ⟨295, 296, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10aa_od3_24 :
    b4_10aa_odBoxOk 3
      ⟨148, 149, 32, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10aa_od3_25 :
    b4_10aa_odBoxOk 3
      ⟨149, 150, 32, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10aa_od3_26 :
    b4_10aa_odBoxOk 3
      ⟨150, 151, 32, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10aa_od3_27 :
    b4_10aa_odBoxOk 3
      ⟨151, 152, 32, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10aa_od3_28 :
    b4_10aa_odBoxOk 3
      ⟨152, 153, 32, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10aa_od3_29 :
    b4_10aa_odBoxOk 3
      ⟨153, 154, 32, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10aa_od3_30 :
    b4_10aa_odBoxOk 3
      ⟨154, 155, 32, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10aa_od3_31 :
    b4_10aa_odBoxOk 3
      ⟨155, 156, 32, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10aa_od3_32 :
    b4_10aa_odBoxOk 3
      ⟨156, 157, 32, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10aa_od3_33 :
    b4_10aa_odBoxOk 3
      ⟨314, 315, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10aa_od3_34 :
    b4_10aa_odBoxOk 3
      ⟨315, 316, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10aa_od3_35 :
    b4_10aa_odBoxOk 3
      ⟨316, 317, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10aa_od3_36 :
    b4_10aa_odBoxOk 3
      ⟨317, 318, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10aa_od3_37 :
    b4_10aa_odBoxOk 3
      ⟨318, 319, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10aa_od3_38 :
    b4_10aa_odBoxOk 3
      ⟨319, 320, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10aa_od3_39 :
    b4_10aa_odBoxOk 3
      ⟨320, 321, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10aa_od3_40 :
    b4_10aa_odBoxOk 3
      ⟨321, 322, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10aa_od3_41 :
    b4_10aa_odBoxOk 3
      ⟨322, 323, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10aa_od3_42 :
    b4_10aa_odBoxOk 3
      ⟨323, 324, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10aa_od3_43 :
    b4_10aa_odBoxOk 3
      ⟨324, 325, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10aa_od3_44 :
    b4_10aa_odBoxOk 3
      ⟨325, 326, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10aa_od3_45 :
    b4_10aa_odBoxOk 3
      ⟨326, 327, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10aa_od3_46 :
    b4_10aa_odBoxOk 3
      ⟨327, 328, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10aa_od3_47 :
    b4_10aa_odBoxOk 3
      ⟨328, 329, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10aa_od3_48 :
    b4_10aa_odBoxOk 3
      ⟨329, 330, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10aa_od3_49 :
    b4_10aa_odBoxOk 3
      ⟨330, 331, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10aa_od3_50 :
    b4_10aa_odBoxOk 3
      ⟨331, 332, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10aa_od3_51 :
    b4_10aa_odBoxOk 3
      ⟨332, 333, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10aa_od3_52 :
    b4_10aa_odBoxOk 3
      ⟨333, 334, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10aa_od3_53 :
    b4_10aa_odBoxOk 3
      ⟨334, 335, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10aa_od3_54 :
    b4_10aa_odBoxOk 3
      ⟨335, 336, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10aa_od3_55 :
    b4_10aa_odBoxOk 3
      ⟨336, 337, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10aa_od3_56 :
    b4_10aa_odBoxOk 3
      ⟨337, 339, 64, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10aa_od3_57 :
    b4_10aa_odBoxOk 3
      ⟨339, 341, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10aa_od3_58 :
    b4_10aa_odBoxOk 3
      ⟨341, 343, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10aa_od3_59 :
    b4_10aa_odBoxOk 3
      ⟨343, 345, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10aa_od3_60 :
    b4_10aa_odBoxOk 3
      ⟨345, 347, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10aa_od3_61 :
    b4_10aa_odBoxOk 3
      ⟨347, 349, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10aa_od3_62 :
    b4_10aa_odBoxOk 3
      ⟨349, 351, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10aa_od3_63 :
    b4_10aa_odBoxOk 3
      ⟨351, 353, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10aa_od3_64 :
    b4_10aa_odBoxOk 3
      ⟨353, 355, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10aa_od3_65 :
    b4_10aa_odBoxOk 3
      ⟨355, 357, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10aa_od3_66 :
    b4_10aa_odBoxOk 3
      ⟨357, 359, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10aa_od3_67 :
    b4_10aa_odBoxOk 3
      ⟨359, 363, 64, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10aa_od3_68 :
    b4_10aa_odBoxOk 3
      ⟨363, 367, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10aa_od3_69 :
    b4_10aa_odBoxOk 3
      ⟨367, 371, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10aa_od3_70 :
    b4_10aa_odBoxOk 3
      ⟨371, 375, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10aa_od3_71 :
    b4_10aa_odBoxOk 3
      ⟨375, 379, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10aa_od3_72 :
    b4_10aa_odBoxOk 3
      ⟨379, 383, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10aa_od3_73 :
    b4_10aa_odBoxOk 3
      ⟨383, 387, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10aa_od3_74 :
    b4_10aa_odBoxOk 3
      ⟨387, 391, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10aa_od3_75 :
    b4_10aa_odBoxOk 3
      ⟨391, 395, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10aa_od3_76 :
    b4_10aa_odBoxOk 3
      ⟨395, 399, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10aa_od3_77 :
    b4_10aa_odBoxOk 3
      ⟨399, 403, 64, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10aa_od3_78 :
    b4_10aa_odBoxOk 3
      ⟨403, 411, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10aa_od3_79 :
    b4_10aa_odBoxOk 3
      ⟨411, 419, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10aa_od3_80 :
    b4_10aa_odBoxOk 3
      ⟨419, 427, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10aa_od3_81 :
    b4_10aa_odBoxOk 3
      ⟨427, 435, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10aa_od3_82 :
    b4_10aa_odBoxOk 3
      ⟨435, 443, 64, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10aa_od3_83 :
    b4_10aa_odBoxOk 3
      ⟨443, 451, 64, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10aa_od3_84 :
    b4_10aa_odBoxOk 3
      ⟨451, 459, 64, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10aa_od3_85 :
    b4_10aa_odBoxOk 3
      ⟨459, 467, 64, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10aa_od3_86 :
    b4_10aa_odBoxOk 3
      ⟨467, 475, 64, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10aa_od3_87 :
    b4_10aa_odBoxOk 3
      ⟨475, 483, 64, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10aa_od3_88 :
    b4_10aa_odBoxOk 3
      ⟨483, 491, 64, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10aa_od3_89 :
    b4_10aa_odBoxOk 3
      ⟨491, 499, 64, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10aa_od3_90 :
    b4_10aa_odBoxOk 3
      ⟨499, 507, 64, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10aa_od3_91 :
    b4_10aa_odBoxOk 3
      ⟨507, 515, 64, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10aa_od3_92 :
    b4_10aa_odBoxOk 3
      ⟨515, 523, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10aa_od3_93 :
    b4_10aa_odBoxOk 3
      ⟨523, 531, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10aa_od3_94 :
    b4_10aa_odBoxOk 3
      ⟨531, 547, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10aa_od3_95 :
    b4_10aa_odBoxOk 3
      ⟨547, 563, 64, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10aa_od3_96 :
    b4_10aa_odBoxOk 3
      ⟨563, 579, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10aa_od3_97 :
    b4_10aa_odBoxOk 3
      ⟨579, 595, 64, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10aa_od3_98 :
    b4_10aa_odBoxOk 3
      ⟨595, 611, 64, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10aa_od3_99 :
    b4_10aa_odBoxOk 3
      ⟨611, 627, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10aa_od3_100 :
    b4_10aa_odBoxOk 3
      ⟨627, 643, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10aa_od3_101 :
    b4_10aa_odBoxOk 3
      ⟨643, 659, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10aa_od3_102 :
    b4_10aa_odBoxOk 3
      ⟨659, 675, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10aa_od3_103 :
    b4_10aa_odBoxOk 3
      ⟨675, 691, 64, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10aa_od3_104 :
    b4_10aa_odBoxOk 3
      ⟨691, 707, 64, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10aa_od3_105 :
    b4_10aa_odBoxOk 3
      ⟨707, 723, 64, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10aa_od3_106 :
    b4_10aa_odBoxOk 3
      ⟨723, 739, 64, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10aa_od3_107 :
    b4_10aa_odBoxOk 3
      ⟨739, 755, 64, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10aa_od3_108 :
    b4_10aa_odBoxOk 3
      ⟨755, 771, 64, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10aa_od3_109 :
    b4_10aa_odBoxOk 3
      ⟨771, 787, 64, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10aa_od3_110 :
    b4_10aa_odBoxOk 3
      ⟨787, 803, 64, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10aa_od3_111 :
    b4_10aa_odBoxOk 3
      ⟨803, 819, 64, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10aa_od3_112 :
    b4_10aa_odBoxOk 3
      ⟨819, 835, 64, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10aa_od3_113 :
    b4_10aa_odBoxOk 3
      ⟨835, 867, 64, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10aa_od3_114 :
    b4_10aa_odBoxOk 3
      ⟨867, 899, 64, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10aa_od3_115 :
    b4_10aa_odBoxOk 3
      ⟨899, 931, 64, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10aa_od3_116 :
    b4_10aa_odBoxOk 3
      ⟨931, 963, 64, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10aa_od3_117 :
    b4_10aa_odBoxOk 3
      ⟨963, 995, 64, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10aa_od3_118 :
    b4_10aa_odBoxOk 3
      ⟨995, 1027, 64, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10aa_od3_119 :
    b4_10aa_odBoxOk 3
      ⟨1027, 1059, 64, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10aa_od3_120 :
    b4_10aa_odBoxOk 3
      ⟨1059, 1091, 64, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10aa_od3_121 :
    b4_10aa_odBoxOk 3
      ⟨1091, 1123, 64, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10aa_od3_122 :
    b4_10aa_odBoxOk 3
      ⟨1123, 1155, 64, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10aa_od3_123 :
    b4_10aa_odBoxOk 3
      ⟨1155, 1187, 64, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10aa_od3_124 :
    b4_10aa_odBoxOk 3
      ⟨1187, 1251, 64, 30, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10aa_od3_125 :
    b4_10aa_odBoxOk 3
      ⟨1251, 1315, 64, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10aa_od3_126 :
    b4_10aa_odBoxOk 3
      ⟨1315, 1379, 64, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10aa_od3_127 :
    b4_10aa_odBoxOk 3
      ⟨1379, 1443, 64, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10aa_od3_128 :
    b4_10aa_odBoxOk 3
      ⟨1443, 1507, 64, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10aa_od3_129 :
    b4_10aa_odBoxOk 3
      ⟨1507, 1571, 64, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10aa_od3_130 :
    b4_10aa_odBoxOk 3
      ⟨1571, 1635, 64, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10aa_od3_131 :
    b4_10aa_odBoxOk 3
      ⟨1635, 1699, 64, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10aa_od3_132 :
    b4_10aa_odBoxOk 3
      ⟨1699, 1763, 64, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10aa_od3_133 :
    b4_10aa_odBoxOk 3
      ⟨1763, 1891, 64, 21, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10aa_od3_134 :
    b4_10aa_odBoxOk 3
      ⟨1891, 2019, 64, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10aa_od3_135 :
    b4_10aa_odBoxOk 3
      ⟨2019, 2147, 64, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10aa_od3_136 :
    b4_10aa_odBoxOk 3
      ⟨2147, 2275, 64, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10aa_od3_137 :
    b4_10aa_odBoxOk 3
      ⟨2275, 2403, 64, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10aa_od3_138 :
    b4_10aa_odBoxOk 3
      ⟨2403, 2531, 64, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10aa_od3_139 :
    b4_10aa_odBoxOk 3
      ⟨2531, 2659, 64, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10aa_od3_140 :
    b4_10aa_odBoxOk 3
      ⟨2659, 2787, 64, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10aa_od3_141 :
    b4_10aa_odBoxOk 3
      ⟨2787, 2915, 64, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10aa_od3_142 :
    b4_10aa_odBoxOk 3
      ⟨2915, 3072, 64, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10aa_od3_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_10aa_pPos b4_10aa_pNeg b4_10aa_pPosCol b4_10aa_pNegCol
      5170 5177 13700 13725 10000 3
      48 1
      345 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_10aa_pPos b4_10aa_pNeg b4_10aa_pPosCol b4_10aa_pNegCol
      5170 5177 13700 13725 10000 3
      48 1
      4 1 (b4_10aa_od3_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10aa_od3_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10aa_od3_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10aa_od3_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10aa_od3_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10aa_od3_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10aa_od3_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10aa_od3_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10aa_od3_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10aa_od3_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10aa_od3_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10aa_od3_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10aa_od3_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10aa_od3_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10aa_od3_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10aa_od3_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10aa_od3_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10aa_od3_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10aa_od3_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10aa_od3_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10aa_od3_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10aa_od3_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10aa_od3_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10aa_od3_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10aa_od3_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10aa_od3_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10aa_od3_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10aa_od3_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10aa_od3_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10aa_od3_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10aa_od3_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10aa_od3_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10aa_od3_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10aa_od3_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10aa_od3_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10aa_od3_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10aa_od3_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10aa_od3_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10aa_od3_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10aa_od3_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10aa_od3_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10aa_od3_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10aa_od3_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10aa_od3_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10aa_od3_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10aa_od3_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10aa_od3_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10aa_od3_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10aa_od3_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10aa_od3_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10aa_od3_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10aa_od3_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10aa_od3_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10aa_od3_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10aa_od3_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10aa_od3_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10aa_od3_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10aa_od3_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10aa_od3_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10aa_od3_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10aa_od3_59 <|
  hr
private theorem b4_10aa_od3_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_10aa_pPos b4_10aa_pNeg b4_10aa_pPosCol b4_10aa_pNegCol
      5170 5177 13700 13725 10000 3
      48 1
      1059 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_10aa_pPos b4_10aa_pNeg b4_10aa_pPosCol b4_10aa_pNegCol
      5170 5177 13700 13725 10000 3
      48 1
      345 64 (b4_10aa_od3_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10aa_od3_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10aa_od3_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10aa_od3_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10aa_od3_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10aa_od3_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10aa_od3_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10aa_od3_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10aa_od3_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10aa_od3_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10aa_od3_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10aa_od3_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10aa_od3_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10aa_od3_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10aa_od3_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10aa_od3_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10aa_od3_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10aa_od3_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10aa_od3_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10aa_od3_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10aa_od3_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10aa_od3_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10aa_od3_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10aa_od3_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10aa_od3_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10aa_od3_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10aa_od3_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10aa_od3_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10aa_od3_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10aa_od3_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10aa_od3_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10aa_od3_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10aa_od3_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10aa_od3_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10aa_od3_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10aa_od3_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10aa_od3_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10aa_od3_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10aa_od3_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10aa_od3_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10aa_od3_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10aa_od3_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10aa_od3_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10aa_od3_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10aa_od3_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10aa_od3_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10aa_od3_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10aa_od3_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10aa_od3_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10aa_od3_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10aa_od3_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10aa_od3_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10aa_od3_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10aa_od3_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10aa_od3_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10aa_od3_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10aa_od3_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10aa_od3_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10aa_od3_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10aa_od3_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10aa_od3_119 <|
  hr
private theorem b4_10aa_od3_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_10aa_pPos b4_10aa_pNeg b4_10aa_pPosCol b4_10aa_pNegCol
      5170 5177 13700 13725 10000 3
      48 1
      1059 64 b4_10aa_od3_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10aa_od3_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10aa_od3_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10aa_od3_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10aa_od3_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10aa_od3_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10aa_od3_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10aa_od3_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10aa_od3_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10aa_od3_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10aa_od3_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10aa_od3_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10aa_od3_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10aa_od3_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10aa_od3_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10aa_od3_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10aa_od3_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10aa_od3_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10aa_od3_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10aa_od3_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10aa_od3_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10aa_od3_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10aa_od3_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10aa_od3_142 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem b4_10aa_od3_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_10aa_pPos b4_10aa_pNeg b4_10aa_pPosCol b4_10aa_pNegCol
      5170 5177 13700 13725 10000 3
      48 1
      4 1 b4_10aa_od3_boxes = true :=
  b4_10aa_od3_ok_s0 <|
  b4_10aa_od3_ok_s1 <|
  b4_10aa_od3_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
