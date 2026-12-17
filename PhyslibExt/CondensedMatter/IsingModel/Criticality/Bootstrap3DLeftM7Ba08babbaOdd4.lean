/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7Ba08babbaCore

/-!
# Mixed Odd Chunk 4 for `[0.512375,0.51275]x[1.33375,1.334375]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [4..4]` for `m7ba_08babba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m7ba_08babba_od4_0 :
    m7ba_08babba_odBoxOk 4
      ⟨40, 41, 8, 43, 10, 4, true⟩ = true := by
  decide +kernel
private theorem m7ba_08babba_od4_1 :
    m7ba_08babba_odBoxOk 4
      ⟨41, 42, 8, 43, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_08babba_od4_2 :
    m7ba_08babba_odBoxOk 4
      ⟨42, 43, 8, 43, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_08babba_od4_3 :
    m7ba_08babba_odBoxOk 4
      ⟨43, 44, 8, 43, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_08babba_od4_4 :
    m7ba_08babba_odBoxOk 4
      ⟨88, 89, 16, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babba_od4_5 :
    m7ba_08babba_odBoxOk 4
      ⟨89, 90, 16, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babba_od4_6 :
    m7ba_08babba_odBoxOk 4
      ⟨90, 91, 16, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babba_od4_7 :
    m7ba_08babba_odBoxOk 4
      ⟨91, 92, 16, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babba_od4_8 :
    m7ba_08babba_odBoxOk 4
      ⟨92, 93, 16, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babba_od4_9 :
    m7ba_08babba_odBoxOk 4
      ⟨93, 94, 16, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babba_od4_10 :
    m7ba_08babba_odBoxOk 4
      ⟨188, 189, 32, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babba_od4_11 :
    m7ba_08babba_odBoxOk 4
      ⟨189, 190, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babba_od4_12 :
    m7ba_08babba_odBoxOk 4
      ⟨190, 191, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babba_od4_13 :
    m7ba_08babba_odBoxOk 4
      ⟨191, 192, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babba_od4_14 :
    m7ba_08babba_odBoxOk 4
      ⟨192, 193, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babba_od4_15 :
    m7ba_08babba_odBoxOk 4
      ⟨193, 194, 32, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babba_od4_16 :
    m7ba_08babba_odBoxOk 4
      ⟨194, 195, 32, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babba_od4_17 :
    m7ba_08babba_odBoxOk 4
      ⟨195, 196, 32, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babba_od4_18 :
    m7ba_08babba_odBoxOk 4
      ⟨196, 197, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babba_od4_19 :
    m7ba_08babba_odBoxOk 4
      ⟨197, 198, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babba_od4_20 :
    m7ba_08babba_odBoxOk 4
      ⟨198, 199, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babba_od4_21 :
    m7ba_08babba_odBoxOk 4
      ⟨199, 200, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babba_od4_22 :
    m7ba_08babba_odBoxOk 4
      ⟨200, 201, 32, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babba_od4_23 :
    m7ba_08babba_odBoxOk 4
      ⟨201, 203, 32, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babba_od4_24 :
    m7ba_08babba_odBoxOk 4
      ⟨203, 205, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babba_od4_25 :
    m7ba_08babba_odBoxOk 4
      ⟨205, 207, 32, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babba_od4_26 :
    m7ba_08babba_odBoxOk 4
      ⟨207, 209, 32, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babba_od4_27 :
    m7ba_08babba_odBoxOk 4
      ⟨209, 211, 32, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babba_od4_28 :
    m7ba_08babba_odBoxOk 4
      ⟨211, 213, 32, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babba_od4_29 :
    m7ba_08babba_odBoxOk 4
      ⟨213, 215, 32, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babba_od4_30 :
    m7ba_08babba_odBoxOk 4
      ⟨215, 217, 32, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babba_od4_31 :
    m7ba_08babba_odBoxOk 4
      ⟨217, 219, 32, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babba_od4_32 :
    m7ba_08babba_odBoxOk 4
      ⟨219, 223, 32, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babba_od4_33 :
    m7ba_08babba_odBoxOk 4
      ⟨223, 227, 32, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babba_od4_34 :
    m7ba_08babba_odBoxOk 4
      ⟨227, 231, 32, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babba_od4_35 :
    m7ba_08babba_odBoxOk 4
      ⟨231, 235, 32, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babba_od4_36 :
    m7ba_08babba_odBoxOk 4
      ⟨235, 239, 32, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babba_od4_37 :
    m7ba_08babba_odBoxOk 4
      ⟨239, 243, 32, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babba_od4_38 :
    m7ba_08babba_odBoxOk 4
      ⟨243, 247, 32, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babba_od4_39 :
    m7ba_08babba_odBoxOk 4
      ⟨247, 251, 32, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babba_od4_40 :
    m7ba_08babba_odBoxOk 4
      ⟨251, 255, 32, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babba_od4_41 :
    m7ba_08babba_odBoxOk 4
      ⟨255, 259, 32, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babba_od4_42 :
    m7ba_08babba_odBoxOk 4
      ⟨259, 263, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babba_od4_43 :
    m7ba_08babba_odBoxOk 4
      ⟨263, 267, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babba_od4_44 :
    m7ba_08babba_odBoxOk 4
      ⟨267, 271, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babba_od4_45 :
    m7ba_08babba_odBoxOk 4
      ⟨271, 275, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babba_od4_46 :
    m7ba_08babba_odBoxOk 4
      ⟨275, 279, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babba_od4_47 :
    m7ba_08babba_odBoxOk 4
      ⟨279, 283, 32, 40, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babba_od4_48 :
    m7ba_08babba_odBoxOk 4
      ⟨283, 287, 32, 40, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babba_od4_49 :
    m7ba_08babba_odBoxOk 4
      ⟨287, 291, 32, 40, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babba_od4_50 :
    m7ba_08babba_odBoxOk 4
      ⟨291, 295, 32, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babba_od4_51 :
    m7ba_08babba_odBoxOk 4
      ⟨295, 299, 32, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babba_od4_52 :
    m7ba_08babba_odBoxOk 4
      ⟨299, 303, 32, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babba_od4_53 :
    m7ba_08babba_odBoxOk 4
      ⟨303, 307, 32, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babba_od4_54 :
    m7ba_08babba_odBoxOk 4
      ⟨307, 311, 32, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babba_od4_55 :
    m7ba_08babba_odBoxOk 4
      ⟨311, 315, 32, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babba_od4_56 :
    m7ba_08babba_odBoxOk 4
      ⟨315, 319, 32, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babba_od4_57 :
    m7ba_08babba_odBoxOk 4
      ⟨319, 323, 32, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babba_od4_58 :
    m7ba_08babba_odBoxOk 4
      ⟨323, 327, 32, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babba_od4_59 :
    m7ba_08babba_odBoxOk 4
      ⟨327, 331, 32, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babba_od4_60 :
    m7ba_08babba_odBoxOk 4
      ⟨331, 335, 32, 38, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babba_od4_61 :
    m7ba_08babba_odBoxOk 4
      ⟨335, 339, 32, 38, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babba_od4_62 :
    m7ba_08babba_odBoxOk 4
      ⟨339, 347, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babba_od4_63 :
    m7ba_08babba_odBoxOk 4
      ⟨347, 355, 32, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babba_od4_64 :
    m7ba_08babba_odBoxOk 4
      ⟨355, 363, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babba_od4_65 :
    m7ba_08babba_odBoxOk 4
      ⟨363, 371, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babba_od4_66 :
    m7ba_08babba_odBoxOk 4
      ⟨371, 379, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babba_od4_67 :
    m7ba_08babba_odBoxOk 4
      ⟨379, 387, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babba_od4_68 :
    m7ba_08babba_odBoxOk 4
      ⟨387, 395, 32, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babba_od4_69 :
    m7ba_08babba_odBoxOk 4
      ⟨395, 403, 32, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babba_od4_70 :
    m7ba_08babba_odBoxOk 4
      ⟨403, 411, 32, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babba_od4_71 :
    m7ba_08babba_odBoxOk 4
      ⟨411, 419, 32, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babba_od4_72 :
    m7ba_08babba_odBoxOk 4
      ⟨419, 427, 32, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babba_od4_73 :
    m7ba_08babba_odBoxOk 4
      ⟨427, 435, 32, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babba_od4_74 :
    m7ba_08babba_odBoxOk 4
      ⟨435, 443, 32, 35, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babba_od4_75 :
    m7ba_08babba_odBoxOk 4
      ⟨443, 451, 32, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babba_od4_76 :
    m7ba_08babba_odBoxOk 4
      ⟨451, 459, 32, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babba_od4_77 :
    m7ba_08babba_odBoxOk 4
      ⟨459, 467, 32, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babba_od4_78 :
    m7ba_08babba_odBoxOk 4
      ⟨467, 475, 32, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babba_od4_79 :
    m7ba_08babba_odBoxOk 4
      ⟨475, 491, 32, 34, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babba_od4_80 :
    m7ba_08babba_odBoxOk 4
      ⟨491, 507, 32, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babba_od4_81 :
    m7ba_08babba_odBoxOk 4
      ⟨507, 523, 32, 33, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babba_od4_82 :
    m7ba_08babba_odBoxOk 4
      ⟨523, 539, 32, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babba_od4_83 :
    m7ba_08babba_odBoxOk 4
      ⟨539, 555, 32, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babba_od4_84 :
    m7ba_08babba_odBoxOk 4
      ⟨555, 571, 32, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babba_od4_85 :
    m7ba_08babba_odBoxOk 4
      ⟨571, 587, 32, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babba_od4_86 :
    m7ba_08babba_odBoxOk 4
      ⟨587, 603, 32, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babba_od4_87 :
    m7ba_08babba_odBoxOk 4
      ⟨603, 619, 32, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babba_od4_88 :
    m7ba_08babba_odBoxOk 4
      ⟨619, 635, 32, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babba_od4_89 :
    m7ba_08babba_odBoxOk 4
      ⟨635, 651, 32, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babba_od4_90 :
    m7ba_08babba_odBoxOk 4
      ⟨651, 667, 32, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babba_od4_91 :
    m7ba_08babba_odBoxOk 4
      ⟨667, 683, 32, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babba_od4_92 :
    m7ba_08babba_odBoxOk 4
      ⟨683, 715, 32, 27, 9, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babba_od4_93 :
    m7ba_08babba_odBoxOk 4
      ⟨715, 747, 32, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babba_od4_94 :
    m7ba_08babba_odBoxOk 4
      ⟨747, 779, 32, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babba_od4_95 :
    m7ba_08babba_odBoxOk 4
      ⟨779, 811, 32, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babba_od4_96 :
    m7ba_08babba_odBoxOk 4
      ⟨811, 843, 32, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babba_od4_97 :
    m7ba_08babba_odBoxOk 4
      ⟨843, 875, 32, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babba_od4_98 :
    m7ba_08babba_odBoxOk 4
      ⟨875, 907, 32, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babba_od4_99 :
    m7ba_08babba_odBoxOk 4
      ⟨907, 939, 32, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babba_od4_100 :
    m7ba_08babba_odBoxOk 4
      ⟨939, 971, 32, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babba_od4_101 :
    m7ba_08babba_odBoxOk 4
      ⟨971, 1003, 32, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babba_od4_102 :
    m7ba_08babba_odBoxOk 4
      ⟨1003, 1035, 32, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babba_od4_103 :
    m7ba_08babba_odBoxOk 4
      ⟨1035, 1067, 32, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babba_od4_104 :
    m7ba_08babba_odBoxOk 4
      ⟨1067, 1131, 32, 15, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babba_od4_105 :
    m7ba_08babba_odBoxOk 4
      ⟨1131, 1195, 32, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babba_od4_106 :
    m7ba_08babba_odBoxOk 4
      ⟨1195, 1259, 32, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babba_od4_107 :
    m7ba_08babba_odBoxOk 4
      ⟨1259, 1323, 32, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babba_od4_108 :
    m7ba_08babba_odBoxOk 4
      ⟨1323, 1387, 32, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babba_od4_109 :
    m7ba_08babba_odBoxOk 4
      ⟨1387, 1451, 32, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babba_od4_110 :
    m7ba_08babba_odBoxOk 4
      ⟨1451, 1536, 32, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babba_od4_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7ba_08babba_pPos m7ba_08babba_pNeg m7ba_08babba_pPosCol m7ba_08babba_pNegCol
      4099 4102 10670 10675 8000 4
      48 1
      331 32 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7ba_08babba_pPos m7ba_08babba_pNeg m7ba_08babba_pPosCol m7ba_08babba_pNegCol
      4099 4102 10670 10675 8000 4
      48 1
      5 1 (m7ba_08babba_od4_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babba_od4_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babba_od4_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babba_od4_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babba_od4_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babba_od4_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babba_od4_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babba_od4_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babba_od4_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babba_od4_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babba_od4_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babba_od4_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babba_od4_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babba_od4_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babba_od4_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babba_od4_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babba_od4_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babba_od4_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babba_od4_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babba_od4_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babba_od4_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babba_od4_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babba_od4_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babba_od4_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babba_od4_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babba_od4_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babba_od4_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babba_od4_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babba_od4_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babba_od4_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babba_od4_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babba_od4_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babba_od4_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babba_od4_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babba_od4_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babba_od4_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babba_od4_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babba_od4_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babba_od4_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babba_od4_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babba_od4_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babba_od4_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babba_od4_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babba_od4_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babba_od4_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babba_od4_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babba_od4_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babba_od4_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babba_od4_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babba_od4_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babba_od4_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babba_od4_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babba_od4_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babba_od4_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babba_od4_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babba_od4_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babba_od4_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babba_od4_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babba_od4_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babba_od4_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babba_od4_59 <|
  hr
private theorem m7ba_08babba_od4_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7ba_08babba_pPos m7ba_08babba_pNeg m7ba_08babba_pPosCol m7ba_08babba_pNegCol
      4099 4102 10670 10675 8000 4
      48 1
      331 32 m7ba_08babba_od4_boxes_c1 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babba_od4_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babba_od4_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babba_od4_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babba_od4_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babba_od4_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babba_od4_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babba_od4_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babba_od4_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babba_od4_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babba_od4_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babba_od4_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babba_od4_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babba_od4_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babba_od4_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babba_od4_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babba_od4_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babba_od4_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babba_od4_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babba_od4_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babba_od4_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babba_od4_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babba_od4_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babba_od4_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babba_od4_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babba_od4_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babba_od4_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babba_od4_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babba_od4_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babba_od4_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babba_od4_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babba_od4_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babba_od4_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babba_od4_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babba_od4_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babba_od4_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babba_od4_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babba_od4_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babba_od4_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babba_od4_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babba_od4_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babba_od4_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babba_od4_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babba_od4_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babba_od4_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babba_od4_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babba_od4_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babba_od4_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babba_od4_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babba_od4_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babba_od4_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babba_od4_110 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m7ba_08babba_od4_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7ba_08babba_pPos m7ba_08babba_pNeg m7ba_08babba_pPosCol m7ba_08babba_pNegCol
      4099 4102 10670 10675 8000 4
      48 1
      5 1 m7ba_08babba_od4_boxes = true :=
  m7ba_08babba_od4_ok_s0 <|
  m7ba_08babba_od4_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
