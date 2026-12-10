/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7BbHiBbR06baCore

/-!
# Mixed Odd Chunk 1 for `[0.514625,0.515]x[1.377188,1.377891]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [1..1]` for `m7hbbr_06ba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m7hbbr_06ba_od1_0 :
    m7hbbr_06ba_odBoxOk 1
      ⟨16, 17, 8, 46, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od1_1 :
    m7hbbr_06ba_odBoxOk 1
      ⟨17, 18, 8, 46, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od1_2 :
    m7hbbr_06ba_odBoxOk 1
      ⟨18, 19, 8, 46, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od1_3 :
    m7hbbr_06ba_odBoxOk 1
      ⟨19, 20, 8, 46, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od1_4 :
    m7hbbr_06ba_odBoxOk 1
      ⟨40, 41, 16, 46, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od1_5 :
    m7hbbr_06ba_odBoxOk 1
      ⟨41, 42, 16, 46, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od1_6 :
    m7hbbr_06ba_odBoxOk 1
      ⟨42, 43, 16, 46, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od1_7 :
    m7hbbr_06ba_odBoxOk 1
      ⟨43, 44, 16, 46, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od1_8 :
    m7hbbr_06ba_odBoxOk 1
      ⟨44, 45, 16, 46, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od1_9 :
    m7hbbr_06ba_odBoxOk 1
      ⟨45, 46, 16, 46, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od1_10 :
    m7hbbr_06ba_odBoxOk 1
      ⟨46, 47, 16, 46, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od1_11 :
    m7hbbr_06ba_odBoxOk 1
      ⟨47, 48, 16, 46, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od1_12 :
    m7hbbr_06ba_odBoxOk 1
      ⟨48, 49, 16, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od1_13 :
    m7hbbr_06ba_odBoxOk 1
      ⟨49, 50, 16, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od1_14 :
    m7hbbr_06ba_odBoxOk 1
      ⟨50, 51, 16, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od1_15 :
    m7hbbr_06ba_odBoxOk 1
      ⟨102, 103, 32, 45, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od1_16 :
    m7hbbr_06ba_odBoxOk 1
      ⟨103, 104, 32, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od1_17 :
    m7hbbr_06ba_odBoxOk 1
      ⟨104, 105, 32, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od1_18 :
    m7hbbr_06ba_odBoxOk 1
      ⟨105, 106, 32, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od1_19 :
    m7hbbr_06ba_odBoxOk 1
      ⟨106, 107, 32, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od1_20 :
    m7hbbr_06ba_odBoxOk 1
      ⟨107, 108, 32, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od1_21 :
    m7hbbr_06ba_odBoxOk 1
      ⟨108, 109, 32, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od1_22 :
    m7hbbr_06ba_odBoxOk 1
      ⟨109, 110, 32, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od1_23 :
    m7hbbr_06ba_odBoxOk 1
      ⟨110, 111, 32, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od1_24 :
    m7hbbr_06ba_odBoxOk 1
      ⟨111, 112, 32, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od1_25 :
    m7hbbr_06ba_odBoxOk 1
      ⟨224, 225, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od1_26 :
    m7hbbr_06ba_odBoxOk 1
      ⟨225, 226, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od1_27 :
    m7hbbr_06ba_odBoxOk 1
      ⟨226, 227, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od1_28 :
    m7hbbr_06ba_odBoxOk 1
      ⟨227, 228, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od1_29 :
    m7hbbr_06ba_odBoxOk 1
      ⟨228, 229, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od1_30 :
    m7hbbr_06ba_odBoxOk 1
      ⟨229, 230, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od1_31 :
    m7hbbr_06ba_odBoxOk 1
      ⟨230, 231, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od1_32 :
    m7hbbr_06ba_odBoxOk 1
      ⟨231, 233, 64, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od1_33 :
    m7hbbr_06ba_odBoxOk 1
      ⟨233, 235, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od1_34 :
    m7hbbr_06ba_odBoxOk 1
      ⟨235, 237, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od1_35 :
    m7hbbr_06ba_odBoxOk 1
      ⟨237, 239, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od1_36 :
    m7hbbr_06ba_odBoxOk 1
      ⟨239, 241, 64, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od1_37 :
    m7hbbr_06ba_odBoxOk 1
      ⟨241, 243, 64, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od1_38 :
    m7hbbr_06ba_odBoxOk 1
      ⟨243, 245, 64, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od1_39 :
    m7hbbr_06ba_odBoxOk 1
      ⟨245, 249, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od1_40 :
    m7hbbr_06ba_odBoxOk 1
      ⟨249, 253, 64, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od1_41 :
    m7hbbr_06ba_odBoxOk 1
      ⟨253, 257, 64, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od1_42 :
    m7hbbr_06ba_odBoxOk 1
      ⟨257, 261, 64, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od1_43 :
    m7hbbr_06ba_odBoxOk 1
      ⟨261, 265, 64, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od1_44 :
    m7hbbr_06ba_odBoxOk 1
      ⟨265, 269, 64, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od1_45 :
    m7hbbr_06ba_odBoxOk 1
      ⟨269, 273, 64, 44, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od1_46 :
    m7hbbr_06ba_odBoxOk 1
      ⟨273, 277, 64, 44, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od1_47 :
    m7hbbr_06ba_odBoxOk 1
      ⟨277, 285, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od1_48 :
    m7hbbr_06ba_odBoxOk 1
      ⟨285, 293, 64, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od1_49 :
    m7hbbr_06ba_odBoxOk 1
      ⟨293, 301, 64, 44, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od1_50 :
    m7hbbr_06ba_odBoxOk 1
      ⟨301, 309, 64, 44, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od1_51 :
    m7hbbr_06ba_odBoxOk 1
      ⟨309, 317, 64, 44, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od1_52 :
    m7hbbr_06ba_odBoxOk 1
      ⟨317, 325, 64, 44, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od1_53 :
    m7hbbr_06ba_odBoxOk 1
      ⟨325, 333, 64, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od1_54 :
    m7hbbr_06ba_odBoxOk 1
      ⟨333, 341, 64, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od1_55 :
    m7hbbr_06ba_odBoxOk 1
      ⟨341, 349, 64, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od1_56 :
    m7hbbr_06ba_odBoxOk 1
      ⟨349, 357, 64, 43, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od1_57 :
    m7hbbr_06ba_odBoxOk 1
      ⟨357, 373, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od1_58 :
    m7hbbr_06ba_odBoxOk 1
      ⟨373, 389, 64, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od1_59 :
    m7hbbr_06ba_odBoxOk 1
      ⟨389, 405, 64, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od1_60 :
    m7hbbr_06ba_odBoxOk 1
      ⟨405, 421, 64, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od1_61 :
    m7hbbr_06ba_odBoxOk 1
      ⟨421, 437, 64, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od1_62 :
    m7hbbr_06ba_odBoxOk 1
      ⟨437, 453, 64, 42, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od1_63 :
    m7hbbr_06ba_odBoxOk 1
      ⟨453, 469, 64, 41, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od1_64 :
    m7hbbr_06ba_odBoxOk 1
      ⟨469, 485, 64, 41, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od1_65 :
    m7hbbr_06ba_odBoxOk 1
      ⟨485, 501, 64, 41, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od1_66 :
    m7hbbr_06ba_odBoxOk 1
      ⟨501, 517, 64, 41, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od1_67 :
    m7hbbr_06ba_odBoxOk 1
      ⟨517, 533, 64, 40, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od1_68 :
    m7hbbr_06ba_odBoxOk 1
      ⟨533, 549, 64, 40, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od1_69 :
    m7hbbr_06ba_odBoxOk 1
      ⟨549, 565, 64, 40, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od1_70 :
    m7hbbr_06ba_odBoxOk 1
      ⟨565, 581, 64, 40, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od1_71 :
    m7hbbr_06ba_odBoxOk 1
      ⟨581, 597, 64, 39, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od1_72 :
    m7hbbr_06ba_odBoxOk 1
      ⟨597, 613, 64, 39, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od1_73 :
    m7hbbr_06ba_odBoxOk 1
      ⟨613, 629, 64, 39, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od1_74 :
    m7hbbr_06ba_odBoxOk 1
      ⟨629, 661, 64, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od1_75 :
    m7hbbr_06ba_odBoxOk 1
      ⟨661, 693, 64, 38, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od1_76 :
    m7hbbr_06ba_odBoxOk 1
      ⟨693, 725, 64, 38, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od1_77 :
    m7hbbr_06ba_odBoxOk 1
      ⟨725, 757, 64, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od1_78 :
    m7hbbr_06ba_odBoxOk 1
      ⟨757, 789, 64, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od1_79 :
    m7hbbr_06ba_odBoxOk 1
      ⟨789, 821, 64, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od1_80 :
    m7hbbr_06ba_odBoxOk 1
      ⟨821, 853, 64, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od1_81 :
    m7hbbr_06ba_odBoxOk 1
      ⟨853, 885, 64, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od1_82 :
    m7hbbr_06ba_odBoxOk 1
      ⟨885, 917, 64, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od1_83 :
    m7hbbr_06ba_odBoxOk 1
      ⟨917, 949, 64, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od1_84 :
    m7hbbr_06ba_odBoxOk 1
      ⟨949, 981, 64, 34, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od1_85 :
    m7hbbr_06ba_odBoxOk 1
      ⟨981, 1013, 64, 33, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od1_86 :
    m7hbbr_06ba_odBoxOk 1
      ⟨1013, 1045, 64, 33, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od1_87 :
    m7hbbr_06ba_odBoxOk 1
      ⟨1045, 1109, 64, 32, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od1_88 :
    m7hbbr_06ba_odBoxOk 1
      ⟨1109, 1173, 64, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od1_89 :
    m7hbbr_06ba_odBoxOk 1
      ⟨1173, 1237, 64, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od1_90 :
    m7hbbr_06ba_odBoxOk 1
      ⟨1237, 1301, 64, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od1_91 :
    m7hbbr_06ba_odBoxOk 1
      ⟨1301, 1365, 64, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od1_92 :
    m7hbbr_06ba_odBoxOk 1
      ⟨1365, 1429, 64, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od1_93 :
    m7hbbr_06ba_odBoxOk 1
      ⟨1429, 1493, 64, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od1_94 :
    m7hbbr_06ba_odBoxOk 1
      ⟨1493, 1557, 64, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od1_95 :
    m7hbbr_06ba_odBoxOk 1
      ⟨1557, 1621, 64, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od1_96 :
    m7hbbr_06ba_odBoxOk 1
      ⟨1621, 1685, 64, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od1_97 :
    m7hbbr_06ba_odBoxOk 1
      ⟨1685, 1749, 64, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od1_98 :
    m7hbbr_06ba_odBoxOk 1
      ⟨1749, 1877, 64, 21, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od1_99 :
    m7hbbr_06ba_odBoxOk 1
      ⟨1877, 2005, 64, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od1_100 :
    m7hbbr_06ba_odBoxOk 1
      ⟨2005, 2133, 64, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od1_101 :
    m7hbbr_06ba_odBoxOk 1
      ⟨2133, 2261, 64, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od1_102 :
    m7hbbr_06ba_odBoxOk 1
      ⟨2261, 2389, 64, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od1_103 :
    m7hbbr_06ba_odBoxOk 1
      ⟨2389, 2517, 64, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od1_104 :
    m7hbbr_06ba_odBoxOk 1
      ⟨2517, 2645, 64, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od1_105 :
    m7hbbr_06ba_odBoxOk 1
      ⟨2645, 2773, 64, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od1_106 :
    m7hbbr_06ba_odBoxOk 1
      ⟨2773, 2901, 64, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od1_107 :
    m7hbbr_06ba_odBoxOk 1
      ⟨2901, 3072, 64, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od1_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7hbbr_06ba_pPos m7hbbr_06ba_pNeg m7hbbr_06ba_pPosCol m7hbbr_06ba_pNegCol
      32936 32960 88140 88185 64000 1
      48 1
      405 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7hbbr_06ba_pPos m7hbbr_06ba_pNeg m7hbbr_06ba_pPosCol m7hbbr_06ba_pNegCol
      32936 32960 88140 88185 64000 1
      48 1
      2 1 (m7hbbr_06ba_od1_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od1_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od1_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od1_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od1_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od1_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od1_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od1_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od1_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od1_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od1_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od1_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od1_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od1_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od1_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od1_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od1_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od1_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od1_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od1_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od1_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od1_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od1_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od1_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od1_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od1_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od1_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od1_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od1_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od1_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od1_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od1_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od1_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od1_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od1_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od1_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od1_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od1_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od1_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od1_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od1_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od1_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od1_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od1_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od1_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od1_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od1_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od1_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od1_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od1_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od1_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od1_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od1_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od1_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od1_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od1_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od1_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od1_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od1_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od1_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od1_59 <|
  hr
private theorem m7hbbr_06ba_od1_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7hbbr_06ba_pPos m7hbbr_06ba_pNeg m7hbbr_06ba_pPosCol m7hbbr_06ba_pNegCol
      32936 32960 88140 88185 64000 1
      48 1
      405 64 m7hbbr_06ba_od1_boxes_c1 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od1_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od1_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od1_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od1_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od1_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od1_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od1_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od1_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od1_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od1_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od1_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od1_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od1_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od1_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od1_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od1_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od1_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od1_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od1_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od1_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od1_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od1_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od1_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od1_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od1_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od1_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od1_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od1_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od1_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od1_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od1_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od1_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od1_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od1_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od1_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od1_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od1_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od1_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od1_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od1_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od1_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od1_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od1_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od1_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od1_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od1_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od1_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od1_107 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m7hbbr_06ba_od1_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7hbbr_06ba_pPos m7hbbr_06ba_pNeg m7hbbr_06ba_pPosCol m7hbbr_06ba_pNegCol
      32936 32960 88140 88185 64000 1
      48 1
      2 1 m7hbbr_06ba_od1_boxes = true :=
  m7hbbr_06ba_od1_ok_s0 <|
  m7hbbr_06ba_od1_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
