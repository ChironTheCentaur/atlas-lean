/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB5ART0500bbbCore

/-!
# Mixed Odd Chunk 8 for `[0.51805,0.5184]x[1.383146,1.3835]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [8..8]` for `b5art5_00bbb` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b5art5_00bbb_od8_0 :
    b5art5_00bbb_odBoxOk 8
      ⟨72, 73, 8, 39, 9, 4, true⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od8_1 :
    b5art5_00bbb_odBoxOk 8
      ⟨73, 74, 8, 39, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od8_2 :
    b5art5_00bbb_odBoxOk 8
      ⟨74, 75, 8, 39, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od8_3 :
    b5art5_00bbb_odBoxOk 8
      ⟨150, 151, 16, 39, 7, 1, true⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od8_4 :
    b5art5_00bbb_odBoxOk 8
      ⟨151, 152, 16, 39, 7, 1, true⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od8_5 :
    b5art5_00bbb_odBoxOk 8
      ⟨152, 153, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od8_6 :
    b5art5_00bbb_odBoxOk 8
      ⟨153, 154, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od8_7 :
    b5art5_00bbb_odBoxOk 8
      ⟨154, 155, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od8_8 :
    b5art5_00bbb_odBoxOk 8
      ⟨155, 156, 16, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od8_9 :
    b5art5_00bbb_odBoxOk 8
      ⟨156, 157, 16, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od8_10 :
    b5art5_00bbb_odBoxOk 8
      ⟨157, 158, 16, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od8_11 :
    b5art5_00bbb_odBoxOk 8
      ⟨316, 317, 32, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od8_12 :
    b5art5_00bbb_odBoxOk 8
      ⟨317, 318, 32, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od8_13 :
    b5art5_00bbb_odBoxOk 8
      ⟨318, 319, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od8_14 :
    b5art5_00bbb_odBoxOk 8
      ⟨319, 320, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od8_15 :
    b5art5_00bbb_odBoxOk 8
      ⟨320, 321, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od8_16 :
    b5art5_00bbb_odBoxOk 8
      ⟨321, 322, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od8_17 :
    b5art5_00bbb_odBoxOk 8
      ⟨322, 323, 32, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od8_18 :
    b5art5_00bbb_odBoxOk 8
      ⟨646, 647, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od8_19 :
    b5art5_00bbb_odBoxOk 8
      ⟨647, 648, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od8_20 :
    b5art5_00bbb_odBoxOk 8
      ⟨648, 649, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od8_21 :
    b5art5_00bbb_odBoxOk 8
      ⟨649, 650, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od8_22 :
    b5art5_00bbb_odBoxOk 8
      ⟨650, 651, 64, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od8_23 :
    b5art5_00bbb_odBoxOk 8
      ⟨651, 652, 64, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od8_24 :
    b5art5_00bbb_odBoxOk 8
      ⟨652, 653, 64, 38, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od8_25 :
    b5art5_00bbb_odBoxOk 8
      ⟨1306, 1307, 128, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od8_26 :
    b5art5_00bbb_odBoxOk 8
      ⟨1307, 1308, 128, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od8_27 :
    b5art5_00bbb_odBoxOk 8
      ⟨1308, 1309, 128, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od8_28 :
    b5art5_00bbb_odBoxOk 8
      ⟨1309, 1310, 128, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od8_29 :
    b5art5_00bbb_odBoxOk 8
      ⟨1310, 1311, 128, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od8_30 :
    b5art5_00bbb_odBoxOk 8
      ⟨1311, 1312, 128, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od8_31 :
    b5art5_00bbb_odBoxOk 8
      ⟨656, 657, 64, 38, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od8_32 :
    b5art5_00bbb_odBoxOk 8
      ⟨657, 658, 64, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od8_33 :
    b5art5_00bbb_odBoxOk 8
      ⟨658, 659, 64, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od8_34 :
    b5art5_00bbb_odBoxOk 8
      ⟨659, 660, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od8_35 :
    b5art5_00bbb_odBoxOk 8
      ⟨660, 661, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od8_36 :
    b5art5_00bbb_odBoxOk 8
      ⟨661, 662, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od8_37 :
    b5art5_00bbb_odBoxOk 8
      ⟨331, 332, 32, 38, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od8_38 :
    b5art5_00bbb_odBoxOk 8
      ⟨332, 333, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od8_39 :
    b5art5_00bbb_odBoxOk 8
      ⟨333, 334, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od8_40 :
    b5art5_00bbb_odBoxOk 8
      ⟨334, 335, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od8_41 :
    b5art5_00bbb_odBoxOk 8
      ⟨335, 336, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od8_42 :
    b5art5_00bbb_odBoxOk 8
      ⟨336, 337, 32, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od8_43 :
    b5art5_00bbb_odBoxOk 8
      ⟨337, 338, 32, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od8_44 :
    b5art5_00bbb_odBoxOk 8
      ⟨338, 339, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od8_45 :
    b5art5_00bbb_odBoxOk 8
      ⟨339, 341, 32, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od8_46 :
    b5art5_00bbb_odBoxOk 8
      ⟨341, 343, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od8_47 :
    b5art5_00bbb_odBoxOk 8
      ⟨343, 345, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od8_48 :
    b5art5_00bbb_odBoxOk 8
      ⟨345, 347, 32, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od8_49 :
    b5art5_00bbb_odBoxOk 8
      ⟨347, 349, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od8_50 :
    b5art5_00bbb_odBoxOk 8
      ⟨349, 351, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od8_51 :
    b5art5_00bbb_odBoxOk 8
      ⟨351, 353, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od8_52 :
    b5art5_00bbb_odBoxOk 8
      ⟨353, 355, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od8_53 :
    b5art5_00bbb_odBoxOk 8
      ⟨355, 357, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od8_54 :
    b5art5_00bbb_odBoxOk 8
      ⟨357, 359, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od8_55 :
    b5art5_00bbb_odBoxOk 8
      ⟨359, 361, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od8_56 :
    b5art5_00bbb_odBoxOk 8
      ⟨361, 363, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od8_57 :
    b5art5_00bbb_odBoxOk 8
      ⟨363, 365, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od8_58 :
    b5art5_00bbb_odBoxOk 8
      ⟨365, 367, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od8_59 :
    b5art5_00bbb_odBoxOk 8
      ⟨367, 371, 32, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od8_60 :
    b5art5_00bbb_odBoxOk 8
      ⟨371, 375, 32, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od8_61 :
    b5art5_00bbb_odBoxOk 8
      ⟨375, 379, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od8_62 :
    b5art5_00bbb_odBoxOk 8
      ⟨379, 383, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od8_63 :
    b5art5_00bbb_odBoxOk 8
      ⟨383, 387, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od8_64 :
    b5art5_00bbb_odBoxOk 8
      ⟨387, 391, 32, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od8_65 :
    b5art5_00bbb_odBoxOk 8
      ⟨391, 395, 32, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od8_66 :
    b5art5_00bbb_odBoxOk 8
      ⟨395, 399, 32, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od8_67 :
    b5art5_00bbb_odBoxOk 8
      ⟨399, 403, 32, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od8_68 :
    b5art5_00bbb_odBoxOk 8
      ⟨403, 407, 32, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od8_69 :
    b5art5_00bbb_odBoxOk 8
      ⟨407, 411, 32, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od8_70 :
    b5art5_00bbb_odBoxOk 8
      ⟨411, 415, 32, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od8_71 :
    b5art5_00bbb_odBoxOk 8
      ⟨415, 419, 32, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od8_72 :
    b5art5_00bbb_odBoxOk 8
      ⟨419, 423, 32, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od8_73 :
    b5art5_00bbb_odBoxOk 8
      ⟨423, 427, 32, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od8_74 :
    b5art5_00bbb_odBoxOk 8
      ⟨427, 431, 32, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od8_75 :
    b5art5_00bbb_odBoxOk 8
      ⟨431, 435, 32, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od8_76 :
    b5art5_00bbb_odBoxOk 8
      ⟨435, 439, 32, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od8_77 :
    b5art5_00bbb_odBoxOk 8
      ⟨439, 443, 32, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od8_78 :
    b5art5_00bbb_odBoxOk 8
      ⟨443, 447, 32, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od8_79 :
    b5art5_00bbb_odBoxOk 8
      ⟨447, 451, 32, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od8_80 :
    b5art5_00bbb_odBoxOk 8
      ⟨451, 455, 32, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od8_81 :
    b5art5_00bbb_odBoxOk 8
      ⟨455, 459, 32, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od8_82 :
    b5art5_00bbb_odBoxOk 8
      ⟨459, 463, 32, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od8_83 :
    b5art5_00bbb_odBoxOk 8
      ⟨463, 467, 32, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od8_84 :
    b5art5_00bbb_odBoxOk 8
      ⟨467, 475, 32, 34, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od8_85 :
    b5art5_00bbb_odBoxOk 8
      ⟨475, 483, 32, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od8_86 :
    b5art5_00bbb_odBoxOk 8
      ⟨483, 491, 32, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od8_87 :
    b5art5_00bbb_odBoxOk 8
      ⟨491, 499, 32, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od8_88 :
    b5art5_00bbb_odBoxOk 8
      ⟨499, 507, 32, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od8_89 :
    b5art5_00bbb_odBoxOk 8
      ⟨507, 515, 32, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od8_90 :
    b5art5_00bbb_odBoxOk 8
      ⟨515, 523, 32, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od8_91 :
    b5art5_00bbb_odBoxOk 8
      ⟨523, 531, 32, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od8_92 :
    b5art5_00bbb_odBoxOk 8
      ⟨531, 539, 32, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od8_93 :
    b5art5_00bbb_odBoxOk 8
      ⟨539, 547, 32, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od8_94 :
    b5art5_00bbb_odBoxOk 8
      ⟨547, 555, 32, 31, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od8_95 :
    b5art5_00bbb_odBoxOk 8
      ⟨555, 563, 32, 31, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od8_96 :
    b5art5_00bbb_odBoxOk 8
      ⟨563, 571, 32, 31, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od8_97 :
    b5art5_00bbb_odBoxOk 8
      ⟨571, 579, 32, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od8_98 :
    b5art5_00bbb_odBoxOk 8
      ⟨579, 587, 32, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od8_99 :
    b5art5_00bbb_odBoxOk 8
      ⟨587, 595, 32, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od8_100 :
    b5art5_00bbb_odBoxOk 8
      ⟨595, 603, 32, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od8_101 :
    b5art5_00bbb_odBoxOk 8
      ⟨603, 611, 32, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od8_102 :
    b5art5_00bbb_odBoxOk 8
      ⟨611, 619, 32, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od8_103 :
    b5art5_00bbb_odBoxOk 8
      ⟨619, 627, 32, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od8_104 :
    b5art5_00bbb_odBoxOk 8
      ⟨627, 635, 32, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od8_105 :
    b5art5_00bbb_odBoxOk 8
      ⟨635, 651, 32, 29, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od8_106 :
    b5art5_00bbb_odBoxOk 8
      ⟨651, 667, 32, 28, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od8_107 :
    b5art5_00bbb_odBoxOk 8
      ⟨667, 683, 32, 28, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od8_108 :
    b5art5_00bbb_odBoxOk 8
      ⟨683, 699, 32, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od8_109 :
    b5art5_00bbb_odBoxOk 8
      ⟨699, 715, 32, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od8_110 :
    b5art5_00bbb_odBoxOk 8
      ⟨715, 731, 32, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od8_111 :
    b5art5_00bbb_odBoxOk 8
      ⟨731, 747, 32, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od8_112 :
    b5art5_00bbb_odBoxOk 8
      ⟨747, 763, 32, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od8_113 :
    b5art5_00bbb_odBoxOk 8
      ⟨763, 779, 32, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od8_114 :
    b5art5_00bbb_odBoxOk 8
      ⟨779, 795, 32, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od8_115 :
    b5art5_00bbb_odBoxOk 8
      ⟨795, 811, 32, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od8_116 :
    b5art5_00bbb_odBoxOk 8
      ⟨811, 827, 32, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od8_117 :
    b5art5_00bbb_odBoxOk 8
      ⟨827, 843, 32, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od8_118 :
    b5art5_00bbb_odBoxOk 8
      ⟨843, 859, 32, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od8_119 :
    b5art5_00bbb_odBoxOk 8
      ⟨859, 875, 32, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od8_120 :
    b5art5_00bbb_odBoxOk 8
      ⟨875, 891, 32, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od8_121 :
    b5art5_00bbb_odBoxOk 8
      ⟨891, 923, 32, 21, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od8_122 :
    b5art5_00bbb_odBoxOk 8
      ⟨923, 955, 32, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od8_123 :
    b5art5_00bbb_odBoxOk 8
      ⟨955, 987, 32, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od8_124 :
    b5art5_00bbb_odBoxOk 8
      ⟨987, 1019, 32, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od8_125 :
    b5art5_00bbb_odBoxOk 8
      ⟨1019, 1051, 32, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od8_126 :
    b5art5_00bbb_odBoxOk 8
      ⟨1051, 1083, 32, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od8_127 :
    b5art5_00bbb_odBoxOk 8
      ⟨1083, 1115, 32, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od8_128 :
    b5art5_00bbb_odBoxOk 8
      ⟨1115, 1147, 32, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od8_129 :
    b5art5_00bbb_odBoxOk 8
      ⟨1147, 1179, 32, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od8_130 :
    b5art5_00bbb_odBoxOk 8
      ⟨1179, 1211, 32, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od8_131 :
    b5art5_00bbb_odBoxOk 8
      ⟨1211, 1243, 32, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od8_132 :
    b5art5_00bbb_odBoxOk 8
      ⟨1243, 1275, 32, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od8_133 :
    b5art5_00bbb_odBoxOk 8
      ⟨1275, 1307, 32, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od8_134 :
    b5art5_00bbb_odBoxOk 8
      ⟨1307, 1339, 32, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od8_135 :
    b5art5_00bbb_odBoxOk 8
      ⟨1339, 1371, 32, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od8_136 :
    b5art5_00bbb_odBoxOk 8
      ⟨1371, 1403, 32, 6, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od8_137 :
    b5art5_00bbb_odBoxOk 8
      ⟨1403, 1467, 32, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od8_138 :
    b5art5_00bbb_odBoxOk 8
      ⟨2934, 3003, 64, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od8_139 :
    b5art5_00bbb_odBoxOk 8
      ⟨3003, 3072, 64, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od8_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5art5_00bbb_pPos b5art5_00bbb_pNeg b5art5_00bbb_pPosCol b5art5_00bbb_pNegCol
      124332 124416 331955 332040 240000 8
      48 1
      371 32 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5art5_00bbb_pPos b5art5_00bbb_pNeg b5art5_00bbb_pPosCol b5art5_00bbb_pNegCol
      124332 124416 331955 332040 240000 8
      48 1
      9 1 (b5art5_00bbb_od8_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od8_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od8_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od8_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od8_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od8_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od8_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od8_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od8_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od8_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od8_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od8_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od8_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od8_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od8_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od8_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od8_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od8_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od8_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od8_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od8_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od8_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od8_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od8_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od8_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od8_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od8_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od8_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od8_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od8_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od8_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od8_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od8_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od8_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od8_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od8_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od8_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od8_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od8_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od8_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od8_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od8_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od8_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od8_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od8_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od8_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od8_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od8_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od8_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od8_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od8_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od8_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od8_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od8_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od8_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od8_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od8_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od8_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od8_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od8_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od8_59 <|
  hr
private theorem b5art5_00bbb_od8_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5art5_00bbb_pPos b5art5_00bbb_pNeg b5art5_00bbb_pPosCol b5art5_00bbb_pNegCol
      124332 124416 331955 332040 240000 8
      48 1
      875 32 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5art5_00bbb_pPos b5art5_00bbb_pNeg b5art5_00bbb_pPosCol b5art5_00bbb_pNegCol
      124332 124416 331955 332040 240000 8
      48 1
      371 32 (b5art5_00bbb_od8_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od8_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od8_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od8_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od8_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od8_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od8_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od8_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od8_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od8_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od8_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od8_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od8_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od8_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od8_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od8_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od8_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od8_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od8_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od8_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od8_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od8_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od8_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od8_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od8_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od8_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od8_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od8_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od8_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od8_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od8_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od8_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od8_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od8_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od8_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od8_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od8_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od8_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od8_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od8_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od8_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od8_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od8_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od8_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od8_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od8_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od8_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od8_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od8_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od8_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od8_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od8_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od8_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od8_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od8_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od8_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od8_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od8_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od8_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od8_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od8_119 <|
  hr
private theorem b5art5_00bbb_od8_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5art5_00bbb_pPos b5art5_00bbb_pNeg b5art5_00bbb_pPosCol b5art5_00bbb_pNegCol
      124332 124416 331955 332040 240000 8
      48 1
      875 32 b5art5_00bbb_od8_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od8_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od8_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od8_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od8_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od8_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od8_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od8_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od8_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od8_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od8_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od8_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od8_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od8_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od8_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od8_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od8_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od8_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od8_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od8_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od8_139 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem b5art5_00bbb_od8_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5art5_00bbb_pPos b5art5_00bbb_pNeg b5art5_00bbb_pPosCol b5art5_00bbb_pNegCol
      124332 124416 331955 332040 240000 8
      48 1
      9 1 b5art5_00bbb_od8_boxes = true :=
  b5art5_00bbb_od8_ok_s0 <|
  b5art5_00bbb_od8_ok_s1 <|
  b5art5_00bbb_od8_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
