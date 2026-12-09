/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7BbLo06bbaCore

/-!
# Mixed Odd Chunk 8 for `[0.51425,0.515]x[1.336875,1.337813]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [8..8]` for `m7bblo_06bba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m7bblo_06bba_od8_0 :
    m7bblo_06bba_odBoxOk 8
      ⟨72, 73, 8, 39, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m7bblo_06bba_od8_1 :
    m7bblo_06bba_odBoxOk 8
      ⟨73, 74, 8, 39, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m7bblo_06bba_od8_2 :
    m7bblo_06bba_odBoxOk 8
      ⟨74, 75, 8, 39, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m7bblo_06bba_od8_3 :
    m7bblo_06bba_odBoxOk 8
      ⟨75, 76, 8, 39, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m7bblo_06bba_od8_4 :
    m7bblo_06bba_odBoxOk 8
      ⟨152, 153, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06bba_od8_5 :
    m7bblo_06bba_odBoxOk 8
      ⟨153, 154, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06bba_od8_6 :
    m7bblo_06bba_odBoxOk 8
      ⟨154, 155, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06bba_od8_7 :
    m7bblo_06bba_odBoxOk 8
      ⟨155, 156, 16, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06bba_od8_8 :
    m7bblo_06bba_odBoxOk 8
      ⟨156, 157, 16, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06bba_od8_9 :
    m7bblo_06bba_odBoxOk 8
      ⟨157, 158, 16, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06bba_od8_10 :
    m7bblo_06bba_odBoxOk 8
      ⟨316, 317, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06bba_od8_11 :
    m7bblo_06bba_odBoxOk 8
      ⟨317, 318, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06bba_od8_12 :
    m7bblo_06bba_odBoxOk 8
      ⟨318, 319, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06bba_od8_13 :
    m7bblo_06bba_odBoxOk 8
      ⟨319, 320, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06bba_od8_14 :
    m7bblo_06bba_odBoxOk 8
      ⟨320, 321, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06bba_od8_15 :
    m7bblo_06bba_odBoxOk 8
      ⟨321, 322, 32, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06bba_od8_16 :
    m7bblo_06bba_odBoxOk 8
      ⟨644, 645, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06bba_od8_17 :
    m7bblo_06bba_odBoxOk 8
      ⟨645, 646, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06bba_od8_18 :
    m7bblo_06bba_odBoxOk 8
      ⟨646, 647, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06bba_od8_19 :
    m7bblo_06bba_odBoxOk 8
      ⟨647, 648, 64, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06bba_od8_20 :
    m7bblo_06bba_odBoxOk 8
      ⟨648, 649, 64, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06bba_od8_21 :
    m7bblo_06bba_odBoxOk 8
      ⟨649, 650, 64, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06bba_od8_22 :
    m7bblo_06bba_odBoxOk 8
      ⟨650, 651, 64, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06bba_od8_23 :
    m7bblo_06bba_odBoxOk 8
      ⟨651, 652, 64, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06bba_od8_24 :
    m7bblo_06bba_odBoxOk 8
      ⟨652, 653, 64, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06bba_od8_25 :
    m7bblo_06bba_odBoxOk 8
      ⟨653, 654, 64, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06bba_od8_26 :
    m7bblo_06bba_odBoxOk 8
      ⟨654, 655, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06bba_od8_27 :
    m7bblo_06bba_odBoxOk 8
      ⟨655, 656, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06bba_od8_28 :
    m7bblo_06bba_odBoxOk 8
      ⟨328, 329, 32, 38, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06bba_od8_29 :
    m7bblo_06bba_odBoxOk 8
      ⟨329, 330, 32, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06bba_od8_30 :
    m7bblo_06bba_odBoxOk 8
      ⟨330, 331, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06bba_od8_31 :
    m7bblo_06bba_odBoxOk 8
      ⟨331, 332, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06bba_od8_32 :
    m7bblo_06bba_odBoxOk 8
      ⟨332, 333, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06bba_od8_33 :
    m7bblo_06bba_odBoxOk 8
      ⟨333, 334, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06bba_od8_34 :
    m7bblo_06bba_odBoxOk 8
      ⟨334, 335, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06bba_od8_35 :
    m7bblo_06bba_odBoxOk 8
      ⟨335, 337, 32, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06bba_od8_36 :
    m7bblo_06bba_odBoxOk 8
      ⟨337, 339, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06bba_od8_37 :
    m7bblo_06bba_odBoxOk 8
      ⟨339, 341, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06bba_od8_38 :
    m7bblo_06bba_odBoxOk 8
      ⟨341, 343, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06bba_od8_39 :
    m7bblo_06bba_odBoxOk 8
      ⟨343, 345, 32, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06bba_od8_40 :
    m7bblo_06bba_odBoxOk 8
      ⟨345, 347, 32, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06bba_od8_41 :
    m7bblo_06bba_odBoxOk 8
      ⟨347, 349, 32, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06bba_od8_42 :
    m7bblo_06bba_odBoxOk 8
      ⟨349, 351, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06bba_od8_43 :
    m7bblo_06bba_odBoxOk 8
      ⟨351, 353, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06bba_od8_44 :
    m7bblo_06bba_odBoxOk 8
      ⟨353, 355, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06bba_od8_45 :
    m7bblo_06bba_odBoxOk 8
      ⟨355, 357, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06bba_od8_46 :
    m7bblo_06bba_odBoxOk 8
      ⟨357, 359, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06bba_od8_47 :
    m7bblo_06bba_odBoxOk 8
      ⟨359, 361, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06bba_od8_48 :
    m7bblo_06bba_odBoxOk 8
      ⟨361, 365, 32, 37, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06bba_od8_49 :
    m7bblo_06bba_odBoxOk 8
      ⟨365, 369, 32, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06bba_od8_50 :
    m7bblo_06bba_odBoxOk 8
      ⟨369, 373, 32, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06bba_od8_51 :
    m7bblo_06bba_odBoxOk 8
      ⟨373, 377, 32, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06bba_od8_52 :
    m7bblo_06bba_odBoxOk 8
      ⟨377, 381, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06bba_od8_53 :
    m7bblo_06bba_odBoxOk 8
      ⟨381, 385, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06bba_od8_54 :
    m7bblo_06bba_odBoxOk 8
      ⟨385, 389, 32, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06bba_od8_55 :
    m7bblo_06bba_odBoxOk 8
      ⟨389, 393, 32, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06bba_od8_56 :
    m7bblo_06bba_odBoxOk 8
      ⟨393, 397, 32, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06bba_od8_57 :
    m7bblo_06bba_odBoxOk 8
      ⟨397, 401, 32, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06bba_od8_58 :
    m7bblo_06bba_odBoxOk 8
      ⟨401, 405, 32, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06bba_od8_59 :
    m7bblo_06bba_odBoxOk 8
      ⟨405, 409, 32, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06bba_od8_60 :
    m7bblo_06bba_odBoxOk 8
      ⟨409, 413, 32, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06bba_od8_61 :
    m7bblo_06bba_odBoxOk 8
      ⟨413, 417, 32, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06bba_od8_62 :
    m7bblo_06bba_odBoxOk 8
      ⟨417, 421, 32, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06bba_od8_63 :
    m7bblo_06bba_odBoxOk 8
      ⟨421, 425, 32, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06bba_od8_64 :
    m7bblo_06bba_odBoxOk 8
      ⟨425, 429, 32, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06bba_od8_65 :
    m7bblo_06bba_odBoxOk 8
      ⟨429, 433, 32, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06bba_od8_66 :
    m7bblo_06bba_odBoxOk 8
      ⟨433, 437, 32, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06bba_od8_67 :
    m7bblo_06bba_odBoxOk 8
      ⟨437, 441, 32, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06bba_od8_68 :
    m7bblo_06bba_odBoxOk 8
      ⟨441, 445, 32, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06bba_od8_69 :
    m7bblo_06bba_odBoxOk 8
      ⟨445, 449, 32, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06bba_od8_70 :
    m7bblo_06bba_odBoxOk 8
      ⟨449, 453, 32, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06bba_od8_71 :
    m7bblo_06bba_odBoxOk 8
      ⟨453, 457, 32, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06bba_od8_72 :
    m7bblo_06bba_odBoxOk 8
      ⟨457, 465, 32, 34, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06bba_od8_73 :
    m7bblo_06bba_odBoxOk 8
      ⟨465, 473, 32, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06bba_od8_74 :
    m7bblo_06bba_odBoxOk 8
      ⟨473, 481, 32, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06bba_od8_75 :
    m7bblo_06bba_odBoxOk 8
      ⟨481, 489, 32, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06bba_od8_76 :
    m7bblo_06bba_odBoxOk 8
      ⟨489, 497, 32, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06bba_od8_77 :
    m7bblo_06bba_odBoxOk 8
      ⟨497, 505, 32, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06bba_od8_78 :
    m7bblo_06bba_odBoxOk 8
      ⟨505, 513, 32, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06bba_od8_79 :
    m7bblo_06bba_odBoxOk 8
      ⟨513, 521, 32, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06bba_od8_80 :
    m7bblo_06bba_odBoxOk 8
      ⟨521, 529, 32, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06bba_od8_81 :
    m7bblo_06bba_odBoxOk 8
      ⟨529, 537, 32, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06bba_od8_82 :
    m7bblo_06bba_odBoxOk 8
      ⟨537, 545, 32, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06bba_od8_83 :
    m7bblo_06bba_odBoxOk 8
      ⟨545, 553, 32, 31, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06bba_od8_84 :
    m7bblo_06bba_odBoxOk 8
      ⟨553, 569, 32, 31, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06bba_od8_85 :
    m7bblo_06bba_odBoxOk 8
      ⟨569, 585, 32, 31, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06bba_od8_86 :
    m7bblo_06bba_odBoxOk 8
      ⟨585, 601, 32, 30, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06bba_od8_87 :
    m7bblo_06bba_odBoxOk 8
      ⟨601, 617, 32, 30, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06bba_od8_88 :
    m7bblo_06bba_odBoxOk 8
      ⟨617, 633, 32, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06bba_od8_89 :
    m7bblo_06bba_odBoxOk 8
      ⟨633, 649, 32, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06bba_od8_90 :
    m7bblo_06bba_odBoxOk 8
      ⟨649, 665, 32, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06bba_od8_91 :
    m7bblo_06bba_odBoxOk 8
      ⟨665, 681, 32, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06bba_od8_92 :
    m7bblo_06bba_odBoxOk 8
      ⟨681, 697, 32, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06bba_od8_93 :
    m7bblo_06bba_odBoxOk 8
      ⟨697, 713, 32, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06bba_od8_94 :
    m7bblo_06bba_odBoxOk 8
      ⟨713, 729, 32, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06bba_od8_95 :
    m7bblo_06bba_odBoxOk 8
      ⟨729, 761, 32, 26, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06bba_od8_96 :
    m7bblo_06bba_odBoxOk 8
      ⟨761, 793, 32, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06bba_od8_97 :
    m7bblo_06bba_odBoxOk 8
      ⟨793, 825, 32, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06bba_od8_98 :
    m7bblo_06bba_odBoxOk 8
      ⟨825, 857, 32, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06bba_od8_99 :
    m7bblo_06bba_odBoxOk 8
      ⟨857, 889, 32, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06bba_od8_100 :
    m7bblo_06bba_odBoxOk 8
      ⟨889, 921, 32, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06bba_od8_101 :
    m7bblo_06bba_odBoxOk 8
      ⟨921, 953, 32, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06bba_od8_102 :
    m7bblo_06bba_odBoxOk 8
      ⟨953, 985, 32, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06bba_od8_103 :
    m7bblo_06bba_odBoxOk 8
      ⟨985, 1017, 32, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06bba_od8_104 :
    m7bblo_06bba_odBoxOk 8
      ⟨1017, 1049, 32, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06bba_od8_105 :
    m7bblo_06bba_odBoxOk 8
      ⟨1049, 1081, 32, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06bba_od8_106 :
    m7bblo_06bba_odBoxOk 8
      ⟨1081, 1145, 32, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06bba_od8_107 :
    m7bblo_06bba_odBoxOk 8
      ⟨1145, 1209, 32, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06bba_od8_108 :
    m7bblo_06bba_odBoxOk 8
      ⟨1209, 1273, 32, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06bba_od8_109 :
    m7bblo_06bba_odBoxOk 8
      ⟨1273, 1337, 32, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06bba_od8_110 :
    m7bblo_06bba_odBoxOk 8
      ⟨1337, 1401, 32, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06bba_od8_111 :
    m7bblo_06bba_odBoxOk 8
      ⟨1401, 1465, 32, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06bba_od8_112 :
    m7bblo_06bba_odBoxOk 8
      ⟨1465, 1536, 32, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06bba_od8_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bblo_06bba_pPos m7bblo_06bba_pNeg m7bblo_06bba_pPosCol m7bblo_06bba_pNegCol
      8228 8240 21390 21405 16000 8
      48 1
      409 32 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bblo_06bba_pPos m7bblo_06bba_pNeg m7bblo_06bba_pPosCol m7bblo_06bba_pNegCol
      8228 8240 21390 21405 16000 8
      48 1
      9 1 (m7bblo_06bba_od8_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06bba_od8_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06bba_od8_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06bba_od8_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06bba_od8_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06bba_od8_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06bba_od8_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06bba_od8_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06bba_od8_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06bba_od8_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06bba_od8_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06bba_od8_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06bba_od8_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06bba_od8_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06bba_od8_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06bba_od8_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06bba_od8_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06bba_od8_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06bba_od8_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06bba_od8_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06bba_od8_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06bba_od8_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06bba_od8_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06bba_od8_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06bba_od8_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06bba_od8_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06bba_od8_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06bba_od8_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06bba_od8_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06bba_od8_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06bba_od8_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06bba_od8_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06bba_od8_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06bba_od8_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06bba_od8_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06bba_od8_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06bba_od8_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06bba_od8_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06bba_od8_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06bba_od8_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06bba_od8_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06bba_od8_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06bba_od8_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06bba_od8_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06bba_od8_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06bba_od8_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06bba_od8_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06bba_od8_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06bba_od8_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06bba_od8_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06bba_od8_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06bba_od8_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06bba_od8_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06bba_od8_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06bba_od8_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06bba_od8_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06bba_od8_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06bba_od8_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06bba_od8_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06bba_od8_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06bba_od8_59 <|
  hr
private theorem m7bblo_06bba_od8_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bblo_06bba_pPos m7bblo_06bba_pNeg m7bblo_06bba_pPosCol m7bblo_06bba_pNegCol
      8228 8240 21390 21405 16000 8
      48 1
      409 32 m7bblo_06bba_od8_boxes_c1 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06bba_od8_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06bba_od8_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06bba_od8_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06bba_od8_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06bba_od8_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06bba_od8_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06bba_od8_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06bba_od8_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06bba_od8_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06bba_od8_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06bba_od8_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06bba_od8_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06bba_od8_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06bba_od8_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06bba_od8_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06bba_od8_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06bba_od8_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06bba_od8_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06bba_od8_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06bba_od8_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06bba_od8_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06bba_od8_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06bba_od8_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06bba_od8_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06bba_od8_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06bba_od8_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06bba_od8_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06bba_od8_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06bba_od8_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06bba_od8_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06bba_od8_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06bba_od8_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06bba_od8_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06bba_od8_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06bba_od8_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06bba_od8_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06bba_od8_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06bba_od8_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06bba_od8_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06bba_od8_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06bba_od8_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06bba_od8_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06bba_od8_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06bba_od8_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06bba_od8_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06bba_od8_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06bba_od8_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06bba_od8_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06bba_od8_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06bba_od8_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06bba_od8_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06bba_od8_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06bba_od8_112 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m7bblo_06bba_od8_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bblo_06bba_pPos m7bblo_06bba_pNeg m7bblo_06bba_pPosCol m7bblo_06bba_pNegCol
      8228 8240 21390 21405 16000 8
      48 1
      9 1 m7bblo_06bba_od8_boxes = true :=
  m7bblo_06bba_od8_ok_s0 <|
  m7bblo_06bba_od8_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
