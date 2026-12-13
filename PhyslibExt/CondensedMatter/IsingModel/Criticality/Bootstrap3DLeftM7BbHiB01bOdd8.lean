/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7BbHiB01bCore

/-!
# Mixed Odd Chunk 8 for `[0.512,0.5135]x[1.374375,1.37625]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [8..8]` for `m7bbhb_01b` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m7bbhb_01b_od8_0 :
    m7bbhb_01b_odBoxOk 8
      ⟨72, 73, 8, 39, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbhb_01b_od8_1 :
    m7bbhb_01b_odBoxOk 8
      ⟨73, 74, 8, 39, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbhb_01b_od8_2 :
    m7bbhb_01b_odBoxOk 8
      ⟨74, 75, 8, 39, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbhb_01b_od8_3 :
    m7bbhb_01b_odBoxOk 8
      ⟨150, 151, 16, 39, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbhb_01b_od8_4 :
    m7bbhb_01b_odBoxOk 8
      ⟨151, 152, 16, 39, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbhb_01b_od8_5 :
    m7bbhb_01b_odBoxOk 8
      ⟨152, 153, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_01b_od8_6 :
    m7bbhb_01b_odBoxOk 8
      ⟨153, 154, 16, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_01b_od8_7 :
    m7bbhb_01b_odBoxOk 8
      ⟨154, 155, 16, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_01b_od8_8 :
    m7bbhb_01b_odBoxOk 8
      ⟨155, 156, 16, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_01b_od8_9 :
    m7bbhb_01b_odBoxOk 8
      ⟨156, 157, 16, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_01b_od8_10 :
    m7bbhb_01b_odBoxOk 8
      ⟨157, 158, 16, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_01b_od8_11 :
    m7bbhb_01b_odBoxOk 8
      ⟨158, 159, 16, 39, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_01b_od8_12 :
    m7bbhb_01b_odBoxOk 8
      ⟨318, 319, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_01b_od8_13 :
    m7bbhb_01b_odBoxOk 8
      ⟨319, 320, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_01b_od8_14 :
    m7bbhb_01b_odBoxOk 8
      ⟨320, 321, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_01b_od8_15 :
    m7bbhb_01b_odBoxOk 8
      ⟨321, 322, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_01b_od8_16 :
    m7bbhb_01b_odBoxOk 8
      ⟨322, 323, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_01b_od8_17 :
    m7bbhb_01b_odBoxOk 8
      ⟨323, 324, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_01b_od8_18 :
    m7bbhb_01b_odBoxOk 8
      ⟨324, 325, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_01b_od8_19 :
    m7bbhb_01b_odBoxOk 8
      ⟨325, 326, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_01b_od8_20 :
    m7bbhb_01b_odBoxOk 8
      ⟨326, 327, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_01b_od8_21 :
    m7bbhb_01b_odBoxOk 8
      ⟨327, 328, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_01b_od8_22 :
    m7bbhb_01b_odBoxOk 8
      ⟨328, 329, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_01b_od8_23 :
    m7bbhb_01b_odBoxOk 8
      ⟨329, 330, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_01b_od8_24 :
    m7bbhb_01b_odBoxOk 8
      ⟨330, 331, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_01b_od8_25 :
    m7bbhb_01b_odBoxOk 8
      ⟨331, 332, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_01b_od8_26 :
    m7bbhb_01b_odBoxOk 8
      ⟨332, 333, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_01b_od8_27 :
    m7bbhb_01b_odBoxOk 8
      ⟨333, 335, 32, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_01b_od8_28 :
    m7bbhb_01b_odBoxOk 8
      ⟨335, 337, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_01b_od8_29 :
    m7bbhb_01b_odBoxOk 8
      ⟨337, 339, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_01b_od8_30 :
    m7bbhb_01b_odBoxOk 8
      ⟨339, 341, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_01b_od8_31 :
    m7bbhb_01b_odBoxOk 8
      ⟨341, 343, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_01b_od8_32 :
    m7bbhb_01b_odBoxOk 8
      ⟨343, 345, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_01b_od8_33 :
    m7bbhb_01b_odBoxOk 8
      ⟨345, 347, 32, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_01b_od8_34 :
    m7bbhb_01b_odBoxOk 8
      ⟨347, 349, 32, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_01b_od8_35 :
    m7bbhb_01b_odBoxOk 8
      ⟨349, 351, 32, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_01b_od8_36 :
    m7bbhb_01b_odBoxOk 8
      ⟨351, 353, 32, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_01b_od8_37 :
    m7bbhb_01b_odBoxOk 8
      ⟨353, 355, 32, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_01b_od8_38 :
    m7bbhb_01b_odBoxOk 8
      ⟨355, 357, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_01b_od8_39 :
    m7bbhb_01b_odBoxOk 8
      ⟨357, 359, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_01b_od8_40 :
    m7bbhb_01b_odBoxOk 8
      ⟨359, 361, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_01b_od8_41 :
    m7bbhb_01b_odBoxOk 8
      ⟨361, 363, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_01b_od8_42 :
    m7bbhb_01b_odBoxOk 8
      ⟨363, 365, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_01b_od8_43 :
    m7bbhb_01b_odBoxOk 8
      ⟨365, 367, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_01b_od8_44 :
    m7bbhb_01b_odBoxOk 8
      ⟨367, 369, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_01b_od8_45 :
    m7bbhb_01b_odBoxOk 8
      ⟨369, 371, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_01b_od8_46 :
    m7bbhb_01b_odBoxOk 8
      ⟨371, 375, 32, 37, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_01b_od8_47 :
    m7bbhb_01b_odBoxOk 8
      ⟨375, 379, 32, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_01b_od8_48 :
    m7bbhb_01b_odBoxOk 8
      ⟨379, 383, 32, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_01b_od8_49 :
    m7bbhb_01b_odBoxOk 8
      ⟨383, 387, 32, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_01b_od8_50 :
    m7bbhb_01b_odBoxOk 8
      ⟨387, 391, 32, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_01b_od8_51 :
    m7bbhb_01b_odBoxOk 8
      ⟨391, 395, 32, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_01b_od8_52 :
    m7bbhb_01b_odBoxOk 8
      ⟨395, 399, 32, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_01b_od8_53 :
    m7bbhb_01b_odBoxOk 8
      ⟨399, 403, 32, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_01b_od8_54 :
    m7bbhb_01b_odBoxOk 8
      ⟨403, 407, 32, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_01b_od8_55 :
    m7bbhb_01b_odBoxOk 8
      ⟨407, 411, 32, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_01b_od8_56 :
    m7bbhb_01b_odBoxOk 8
      ⟨411, 415, 32, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_01b_od8_57 :
    m7bbhb_01b_odBoxOk 8
      ⟨415, 419, 32, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_01b_od8_58 :
    m7bbhb_01b_odBoxOk 8
      ⟨419, 423, 32, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_01b_od8_59 :
    m7bbhb_01b_odBoxOk 8
      ⟨423, 427, 32, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_01b_od8_60 :
    m7bbhb_01b_odBoxOk 8
      ⟨427, 431, 32, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_01b_od8_61 :
    m7bbhb_01b_odBoxOk 8
      ⟨431, 435, 32, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_01b_od8_62 :
    m7bbhb_01b_odBoxOk 8
      ⟨435, 439, 32, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_01b_od8_63 :
    m7bbhb_01b_odBoxOk 8
      ⟨439, 443, 32, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_01b_od8_64 :
    m7bbhb_01b_odBoxOk 8
      ⟨443, 447, 32, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_01b_od8_65 :
    m7bbhb_01b_odBoxOk 8
      ⟨447, 451, 32, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_01b_od8_66 :
    m7bbhb_01b_odBoxOk 8
      ⟨451, 459, 32, 34, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_01b_od8_67 :
    m7bbhb_01b_odBoxOk 8
      ⟨459, 467, 32, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_01b_od8_68 :
    m7bbhb_01b_odBoxOk 8
      ⟨467, 475, 32, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_01b_od8_69 :
    m7bbhb_01b_odBoxOk 8
      ⟨475, 483, 32, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_01b_od8_70 :
    m7bbhb_01b_odBoxOk 8
      ⟨483, 491, 32, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_01b_od8_71 :
    m7bbhb_01b_odBoxOk 8
      ⟨491, 499, 32, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_01b_od8_72 :
    m7bbhb_01b_odBoxOk 8
      ⟨499, 507, 32, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_01b_od8_73 :
    m7bbhb_01b_odBoxOk 8
      ⟨507, 515, 32, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_01b_od8_74 :
    m7bbhb_01b_odBoxOk 8
      ⟨515, 523, 32, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_01b_od8_75 :
    m7bbhb_01b_odBoxOk 8
      ⟨523, 531, 32, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_01b_od8_76 :
    m7bbhb_01b_odBoxOk 8
      ⟨531, 539, 32, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_01b_od8_77 :
    m7bbhb_01b_odBoxOk 8
      ⟨539, 547, 32, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_01b_od8_78 :
    m7bbhb_01b_odBoxOk 8
      ⟨547, 555, 32, 31, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_01b_od8_79 :
    m7bbhb_01b_odBoxOk 8
      ⟨555, 571, 32, 31, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_01b_od8_80 :
    m7bbhb_01b_odBoxOk 8
      ⟨571, 587, 32, 31, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_01b_od8_81 :
    m7bbhb_01b_odBoxOk 8
      ⟨587, 603, 32, 30, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_01b_od8_82 :
    m7bbhb_01b_odBoxOk 8
      ⟨603, 619, 32, 30, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_01b_od8_83 :
    m7bbhb_01b_odBoxOk 8
      ⟨619, 635, 32, 29, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_01b_od8_84 :
    m7bbhb_01b_odBoxOk 8
      ⟨635, 651, 32, 29, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_01b_od8_85 :
    m7bbhb_01b_odBoxOk 8
      ⟨651, 667, 32, 28, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_01b_od8_86 :
    m7bbhb_01b_odBoxOk 8
      ⟨667, 683, 32, 28, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_01b_od8_87 :
    m7bbhb_01b_odBoxOk 8
      ⟨683, 699, 32, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_01b_od8_88 :
    m7bbhb_01b_odBoxOk 8
      ⟨699, 715, 32, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_01b_od8_89 :
    m7bbhb_01b_odBoxOk 8
      ⟨715, 731, 32, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_01b_od8_90 :
    m7bbhb_01b_odBoxOk 8
      ⟨731, 747, 32, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_01b_od8_91 :
    m7bbhb_01b_odBoxOk 8
      ⟨747, 779, 32, 25, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_01b_od8_92 :
    m7bbhb_01b_odBoxOk 8
      ⟨779, 811, 32, 24, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_01b_od8_93 :
    m7bbhb_01b_odBoxOk 8
      ⟨811, 843, 32, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_01b_od8_94 :
    m7bbhb_01b_odBoxOk 8
      ⟨843, 875, 32, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_01b_od8_95 :
    m7bbhb_01b_odBoxOk 8
      ⟨875, 907, 32, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_01b_od8_96 :
    m7bbhb_01b_odBoxOk 8
      ⟨907, 939, 32, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_01b_od8_97 :
    m7bbhb_01b_odBoxOk 8
      ⟨939, 971, 32, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_01b_od8_98 :
    m7bbhb_01b_odBoxOk 8
      ⟨971, 1003, 32, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_01b_od8_99 :
    m7bbhb_01b_odBoxOk 8
      ⟨1003, 1035, 32, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_01b_od8_100 :
    m7bbhb_01b_odBoxOk 8
      ⟨1035, 1067, 32, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_01b_od8_101 :
    m7bbhb_01b_odBoxOk 8
      ⟨1067, 1099, 32, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_01b_od8_102 :
    m7bbhb_01b_odBoxOk 8
      ⟨1099, 1131, 32, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_01b_od8_103 :
    m7bbhb_01b_odBoxOk 8
      ⟨1131, 1195, 32, 13, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_01b_od8_104 :
    m7bbhb_01b_odBoxOk 8
      ⟨1195, 1259, 32, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_01b_od8_105 :
    m7bbhb_01b_odBoxOk 8
      ⟨1259, 1323, 32, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_01b_od8_106 :
    m7bbhb_01b_odBoxOk 8
      ⟨1323, 1387, 32, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_01b_od8_107 :
    m7bbhb_01b_odBoxOk 8
      ⟨1387, 1451, 32, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_01b_od8_108 :
    m7bbhb_01b_odBoxOk 8
      ⟨1451, 1536, 32, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_01b_od8_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bbhb_01b_pPos m7bbhb_01b_pNeg m7bbhb_01b_pPosCol m7bbhb_01b_pNegCol
      4096 4108 10995 11010 8000 8
      48 1
      427 32 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bbhb_01b_pPos m7bbhb_01b_pNeg m7bbhb_01b_pPosCol m7bbhb_01b_pNegCol
      4096 4108 10995 11010 8000 8
      48 1
      9 1 (m7bbhb_01b_od8_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_01b_od8_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_01b_od8_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_01b_od8_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_01b_od8_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_01b_od8_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_01b_od8_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_01b_od8_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_01b_od8_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_01b_od8_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_01b_od8_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_01b_od8_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_01b_od8_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_01b_od8_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_01b_od8_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_01b_od8_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_01b_od8_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_01b_od8_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_01b_od8_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_01b_od8_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_01b_od8_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_01b_od8_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_01b_od8_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_01b_od8_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_01b_od8_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_01b_od8_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_01b_od8_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_01b_od8_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_01b_od8_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_01b_od8_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_01b_od8_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_01b_od8_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_01b_od8_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_01b_od8_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_01b_od8_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_01b_od8_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_01b_od8_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_01b_od8_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_01b_od8_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_01b_od8_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_01b_od8_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_01b_od8_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_01b_od8_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_01b_od8_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_01b_od8_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_01b_od8_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_01b_od8_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_01b_od8_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_01b_od8_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_01b_od8_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_01b_od8_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_01b_od8_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_01b_od8_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_01b_od8_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_01b_od8_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_01b_od8_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_01b_od8_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_01b_od8_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_01b_od8_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_01b_od8_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_01b_od8_59 <|
  hr
private theorem m7bbhb_01b_od8_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bbhb_01b_pPos m7bbhb_01b_pNeg m7bbhb_01b_pPosCol m7bbhb_01b_pNegCol
      4096 4108 10995 11010 8000 8
      48 1
      427 32 m7bbhb_01b_od8_boxes_c1 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_01b_od8_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_01b_od8_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_01b_od8_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_01b_od8_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_01b_od8_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_01b_od8_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_01b_od8_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_01b_od8_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_01b_od8_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_01b_od8_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_01b_od8_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_01b_od8_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_01b_od8_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_01b_od8_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_01b_od8_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_01b_od8_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_01b_od8_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_01b_od8_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_01b_od8_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_01b_od8_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_01b_od8_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_01b_od8_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_01b_od8_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_01b_od8_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_01b_od8_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_01b_od8_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_01b_od8_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_01b_od8_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_01b_od8_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_01b_od8_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_01b_od8_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_01b_od8_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_01b_od8_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_01b_od8_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_01b_od8_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_01b_od8_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_01b_od8_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_01b_od8_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_01b_od8_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_01b_od8_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_01b_od8_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_01b_od8_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_01b_od8_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_01b_od8_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_01b_od8_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_01b_od8_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_01b_od8_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_01b_od8_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_01b_od8_108 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m7bbhb_01b_od8_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bbhb_01b_pPos m7bbhb_01b_pNeg m7bbhb_01b_pPosCol m7bbhb_01b_pNegCol
      4096 4108 10995 11010 8000 8
      48 1
      9 1 m7bbhb_01b_od8_boxes = true :=
  m7bbhb_01b_od8_ok_s0 <|
  m7bbhb_01b_od8_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
