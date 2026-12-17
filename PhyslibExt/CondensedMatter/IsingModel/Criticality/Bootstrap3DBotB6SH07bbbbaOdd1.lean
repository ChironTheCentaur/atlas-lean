/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6SH07bbbbaCore

/-!
# Mixed Odd Chunk 1 for `[0.517656,0.5177]x[1.397875,1.397938]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [1..1]` for `b6sh_07bbbba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b6sh_07bbbba_od1_0 :
    b6sh_07bbbba_odBoxOk 1
      ⟨32, 33, 16, 46, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od1_1 :
    b6sh_07bbbba_odBoxOk 1
      ⟨33, 34, 16, 46, 12, 0, true⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od1_2 :
    b6sh_07bbbba_odBoxOk 1
      ⟨17, 18, 8, 46, 10, 3, true⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od1_3 :
    b6sh_07bbbba_odBoxOk 1
      ⟨18, 19, 8, 46, 10, 0, true⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od1_4 :
    b6sh_07bbbba_odBoxOk 1
      ⟨19, 20, 8, 46, 9, 0, true⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od1_5 :
    b6sh_07bbbba_odBoxOk 1
      ⟨40, 41, 16, 46, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od1_6 :
    b6sh_07bbbba_odBoxOk 1
      ⟨41, 42, 16, 46, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od1_7 :
    b6sh_07bbbba_odBoxOk 1
      ⟨42, 43, 16, 46, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od1_8 :
    b6sh_07bbbba_odBoxOk 1
      ⟨43, 45, 16, 46, 9, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od1_9 :
    b6sh_07bbbba_odBoxOk 1
      ⟨45, 47, 16, 46, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od1_10 :
    b6sh_07bbbba_odBoxOk 1
      ⟨47, 49, 16, 46, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od1_11 :
    b6sh_07bbbba_odBoxOk 1
      ⟨49, 51, 16, 45, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od1_12 :
    b6sh_07bbbba_odBoxOk 1
      ⟨51, 53, 16, 45, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od1_13 :
    b6sh_07bbbba_odBoxOk 1
      ⟨53, 55, 16, 45, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od1_14 :
    b6sh_07bbbba_odBoxOk 1
      ⟨55, 57, 16, 45, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od1_15 :
    b6sh_07bbbba_odBoxOk 1
      ⟨57, 59, 16, 45, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od1_16 :
    b6sh_07bbbba_odBoxOk 1
      ⟨59, 61, 16, 45, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od1_17 :
    b6sh_07bbbba_odBoxOk 1
      ⟨61, 63, 16, 45, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od1_18 :
    b6sh_07bbbba_odBoxOk 1
      ⟨63, 65, 16, 45, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od1_19 :
    b6sh_07bbbba_odBoxOk 1
      ⟨65, 67, 16, 44, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od1_20 :
    b6sh_07bbbba_odBoxOk 1
      ⟨67, 69, 16, 44, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od1_21 :
    b6sh_07bbbba_odBoxOk 1
      ⟨69, 71, 16, 44, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od1_22 :
    b6sh_07bbbba_odBoxOk 1
      ⟨71, 75, 16, 44, 9, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od1_23 :
    b6sh_07bbbba_odBoxOk 1
      ⟨75, 79, 16, 44, 9, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od1_24 :
    b6sh_07bbbba_odBoxOk 1
      ⟨79, 83, 16, 44, 9, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od1_25 :
    b6sh_07bbbba_odBoxOk 1
      ⟨83, 87, 16, 43, 9, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od1_26 :
    b6sh_07bbbba_odBoxOk 1
      ⟨87, 91, 16, 43, 9, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od1_27 :
    b6sh_07bbbba_odBoxOk 1
      ⟨91, 95, 16, 43, 9, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od1_28 :
    b6sh_07bbbba_odBoxOk 1
      ⟨95, 99, 16, 43, 9, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od1_29 :
    b6sh_07bbbba_odBoxOk 1
      ⟨99, 103, 16, 42, 9, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od1_30 :
    b6sh_07bbbba_odBoxOk 1
      ⟨103, 107, 16, 42, 9, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od1_31 :
    b6sh_07bbbba_odBoxOk 1
      ⟨107, 111, 16, 42, 9, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od1_32 :
    b6sh_07bbbba_odBoxOk 1
      ⟨111, 115, 16, 42, 11, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od1_33 :
    b6sh_07bbbba_odBoxOk 1
      ⟨115, 119, 16, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od1_34 :
    b6sh_07bbbba_odBoxOk 1
      ⟨119, 121, 16, 41, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od1_35 :
    b6sh_07bbbba_odBoxOk 1
      ⟨121, 123, 16, 41, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od1_36 :
    b6sh_07bbbba_odBoxOk 1
      ⟨123, 125, 16, 41, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od1_37 :
    b6sh_07bbbba_odBoxOk 1
      ⟨125, 127, 16, 41, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od1_38 :
    b6sh_07bbbba_odBoxOk 1
      ⟨127, 129, 16, 41, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od1_39 :
    b6sh_07bbbba_odBoxOk 1
      ⟨129, 131, 16, 40, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od1_40 :
    b6sh_07bbbba_odBoxOk 1
      ⟨131, 133, 16, 40, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od1_41 :
    b6sh_07bbbba_odBoxOk 1
      ⟨133, 135, 16, 40, 9, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od1_42 :
    b6sh_07bbbba_odBoxOk 1
      ⟨135, 137, 16, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od1_43 :
    b6sh_07bbbba_odBoxOk 1
      ⟨137, 139, 16, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od1_44 :
    b6sh_07bbbba_odBoxOk 1
      ⟨139, 141, 16, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od1_45 :
    b6sh_07bbbba_odBoxOk 1
      ⟨141, 143, 16, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od1_46 :
    b6sh_07bbbba_odBoxOk 1
      ⟨143, 145, 16, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od1_47 :
    b6sh_07bbbba_odBoxOk 1
      ⟨145, 147, 16, 39, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od1_48 :
    b6sh_07bbbba_odBoxOk 1
      ⟨147, 148, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od1_49 :
    b6sh_07bbbba_odBoxOk 1
      ⟨148, 149, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od1_50 :
    b6sh_07bbbba_odBoxOk 1
      ⟨149, 150, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od1_51 :
    b6sh_07bbbba_odBoxOk 1
      ⟨150, 151, 16, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od1_52 :
    b6sh_07bbbba_odBoxOk 1
      ⟨151, 152, 16, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od1_53 :
    b6sh_07bbbba_odBoxOk 1
      ⟨152, 153, 16, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od1_54 :
    b6sh_07bbbba_odBoxOk 1
      ⟨153, 154, 16, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od1_55 :
    b6sh_07bbbba_odBoxOk 1
      ⟨308, 309, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od1_56 :
    b6sh_07bbbba_odBoxOk 1
      ⟨309, 310, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od1_57 :
    b6sh_07bbbba_odBoxOk 1
      ⟨310, 311, 32, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od1_58 :
    b6sh_07bbbba_odBoxOk 1
      ⟨311, 312, 32, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od1_59 :
    b6sh_07bbbba_odBoxOk 1
      ⟨312, 313, 32, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od1_60 :
    b6sh_07bbbba_odBoxOk 1
      ⟨313, 314, 32, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od1_61 :
    b6sh_07bbbba_odBoxOk 1
      ⟨314, 315, 32, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od1_62 :
    b6sh_07bbbba_odBoxOk 1
      ⟨315, 316, 32, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od1_63 :
    b6sh_07bbbba_odBoxOk 1
      ⟨316, 317, 32, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od1_64 :
    b6sh_07bbbba_odBoxOk 1
      ⟨317, 318, 32, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od1_65 :
    b6sh_07bbbba_odBoxOk 1
      ⟨318, 319, 32, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od1_66 :
    b6sh_07bbbba_odBoxOk 1
      ⟨319, 320, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od1_67 :
    b6sh_07bbbba_odBoxOk 1
      ⟨320, 321, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od1_68 :
    b6sh_07bbbba_odBoxOk 1
      ⟨321, 323, 32, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od1_69 :
    b6sh_07bbbba_odBoxOk 1
      ⟨323, 325, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od1_70 :
    b6sh_07bbbba_odBoxOk 1
      ⟨325, 327, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od1_71 :
    b6sh_07bbbba_odBoxOk 1
      ⟨327, 329, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od1_72 :
    b6sh_07bbbba_odBoxOk 1
      ⟨329, 331, 32, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od1_73 :
    b6sh_07bbbba_odBoxOk 1
      ⟨331, 333, 32, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od1_74 :
    b6sh_07bbbba_odBoxOk 1
      ⟨333, 335, 32, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od1_75 :
    b6sh_07bbbba_odBoxOk 1
      ⟨335, 339, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od1_76 :
    b6sh_07bbbba_odBoxOk 1
      ⟨339, 343, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od1_77 :
    b6sh_07bbbba_odBoxOk 1
      ⟨343, 347, 32, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od1_78 :
    b6sh_07bbbba_odBoxOk 1
      ⟨347, 351, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od1_79 :
    b6sh_07bbbba_odBoxOk 1
      ⟨351, 355, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od1_80 :
    b6sh_07bbbba_odBoxOk 1
      ⟨355, 359, 32, 37, 9, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od1_81 :
    b6sh_07bbbba_odBoxOk 1
      ⟨359, 363, 32, 37, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od1_82 :
    b6sh_07bbbba_odBoxOk 1
      ⟨363, 367, 32, 37, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od1_83 :
    b6sh_07bbbba_odBoxOk 1
      ⟨367, 371, 32, 37, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od1_84 :
    b6sh_07bbbba_odBoxOk 1
      ⟨371, 379, 32, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od1_85 :
    b6sh_07bbbba_odBoxOk 1
      ⟨379, 387, 32, 37, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od1_86 :
    b6sh_07bbbba_odBoxOk 1
      ⟨387, 395, 32, 36, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od1_87 :
    b6sh_07bbbba_odBoxOk 1
      ⟨395, 403, 32, 36, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od1_88 :
    b6sh_07bbbba_odBoxOk 1
      ⟨403, 411, 32, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od1_89 :
    b6sh_07bbbba_odBoxOk 1
      ⟨411, 419, 32, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od1_90 :
    b6sh_07bbbba_odBoxOk 1
      ⟨419, 427, 32, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od1_91 :
    b6sh_07bbbba_odBoxOk 1
      ⟨427, 435, 32, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od1_92 :
    b6sh_07bbbba_odBoxOk 1
      ⟨435, 443, 32, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od1_93 :
    b6sh_07bbbba_odBoxOk 1
      ⟨443, 451, 32, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od1_94 :
    b6sh_07bbbba_odBoxOk 1
      ⟨451, 459, 32, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od1_95 :
    b6sh_07bbbba_odBoxOk 1
      ⟨459, 475, 32, 34, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od1_96 :
    b6sh_07bbbba_odBoxOk 1
      ⟨475, 491, 32, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od1_97 :
    b6sh_07bbbba_odBoxOk 1
      ⟨491, 507, 32, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od1_98 :
    b6sh_07bbbba_odBoxOk 1
      ⟨507, 523, 32, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od1_99 :
    b6sh_07bbbba_odBoxOk 1
      ⟨523, 539, 32, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od1_100 :
    b6sh_07bbbba_odBoxOk 1
      ⟨539, 555, 32, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od1_101 :
    b6sh_07bbbba_odBoxOk 1
      ⟨555, 571, 32, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od1_102 :
    b6sh_07bbbba_odBoxOk 1
      ⟨571, 587, 32, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od1_103 :
    b6sh_07bbbba_odBoxOk 1
      ⟨587, 603, 32, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od1_104 :
    b6sh_07bbbba_odBoxOk 1
      ⟨603, 619, 32, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od1_105 :
    b6sh_07bbbba_odBoxOk 1
      ⟨619, 635, 32, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od1_106 :
    b6sh_07bbbba_odBoxOk 1
      ⟨635, 651, 32, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od1_107 :
    b6sh_07bbbba_odBoxOk 1
      ⟨651, 683, 32, 28, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od1_108 :
    b6sh_07bbbba_odBoxOk 1
      ⟨683, 715, 32, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od1_109 :
    b6sh_07bbbba_odBoxOk 1
      ⟨715, 747, 32, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od1_110 :
    b6sh_07bbbba_odBoxOk 1
      ⟨747, 779, 32, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od1_111 :
    b6sh_07bbbba_odBoxOk 1
      ⟨779, 811, 32, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od1_112 :
    b6sh_07bbbba_odBoxOk 1
      ⟨811, 843, 32, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od1_113 :
    b6sh_07bbbba_odBoxOk 1
      ⟨843, 875, 32, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od1_114 :
    b6sh_07bbbba_odBoxOk 1
      ⟨875, 907, 32, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od1_115 :
    b6sh_07bbbba_odBoxOk 1
      ⟨907, 939, 32, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od1_116 :
    b6sh_07bbbba_odBoxOk 1
      ⟨939, 971, 32, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od1_117 :
    b6sh_07bbbba_odBoxOk 1
      ⟨971, 1003, 32, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od1_118 :
    b6sh_07bbbba_odBoxOk 1
      ⟨1003, 1035, 32, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od1_119 :
    b6sh_07bbbba_odBoxOk 1
      ⟨1035, 1067, 32, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od1_120 :
    b6sh_07bbbba_odBoxOk 1
      ⟨1067, 1099, 32, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od1_121 :
    b6sh_07bbbba_odBoxOk 1
      ⟨1099, 1163, 32, 14, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od1_122 :
    b6sh_07bbbba_odBoxOk 1
      ⟨1163, 1227, 32, 12, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od1_123 :
    b6sh_07bbbba_odBoxOk 1
      ⟨1227, 1291, 32, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od1_124 :
    b6sh_07bbbba_odBoxOk 1
      ⟨1291, 1355, 32, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od1_125 :
    b6sh_07bbbba_odBoxOk 1
      ⟨1355, 1419, 32, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od1_126 :
    b6sh_07bbbba_odBoxOk 1
      ⟨2838, 2955, 64, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od1_127 :
    b6sh_07bbbba_odBoxOk 1
      ⟨2955, 3072, 64, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od1_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6sh_07bbbba_pPos b6sh_07bbbba_pNeg b6sh_07bbbba_pPosCol b6sh_07bbbba_pNegCol
      82825 82832 223660 223670 160000 1
      48 1
      313 32 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6sh_07bbbba_pPos b6sh_07bbbba_pNeg b6sh_07bbbba_pPosCol b6sh_07bbbba_pNegCol
      82825 82832 223660 223670 160000 1
      48 1
      2 1 (b6sh_07bbbba_od1_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od1_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od1_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od1_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od1_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od1_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od1_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od1_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od1_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od1_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od1_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od1_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od1_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od1_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od1_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od1_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od1_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od1_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od1_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od1_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od1_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od1_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od1_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od1_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od1_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od1_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od1_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od1_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od1_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od1_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od1_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od1_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od1_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od1_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od1_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od1_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od1_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od1_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od1_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od1_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od1_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od1_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od1_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od1_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od1_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od1_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od1_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od1_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od1_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od1_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od1_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od1_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od1_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od1_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od1_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od1_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od1_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od1_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od1_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od1_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od1_59 <|
  hr
private theorem b6sh_07bbbba_od1_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6sh_07bbbba_pPos b6sh_07bbbba_pNeg b6sh_07bbbba_pPosCol b6sh_07bbbba_pNegCol
      82825 82832 223660 223670 160000 1
      48 1
      1067 32 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6sh_07bbbba_pPos b6sh_07bbbba_pNeg b6sh_07bbbba_pPosCol b6sh_07bbbba_pNegCol
      82825 82832 223660 223670 160000 1
      48 1
      313 32 (b6sh_07bbbba_od1_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od1_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od1_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od1_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od1_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od1_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od1_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od1_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od1_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od1_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od1_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od1_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od1_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od1_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od1_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od1_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od1_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od1_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od1_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od1_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od1_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od1_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od1_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od1_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od1_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od1_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od1_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od1_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od1_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od1_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od1_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od1_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od1_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od1_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od1_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od1_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od1_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od1_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od1_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od1_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od1_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od1_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od1_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od1_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od1_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od1_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od1_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od1_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od1_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od1_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od1_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od1_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od1_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od1_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od1_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od1_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od1_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od1_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od1_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od1_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od1_119 <|
  hr
private theorem b6sh_07bbbba_od1_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6sh_07bbbba_pPos b6sh_07bbbba_pNeg b6sh_07bbbba_pPosCol b6sh_07bbbba_pNegCol
      82825 82832 223660 223670 160000 1
      48 1
      1067 32 b6sh_07bbbba_od1_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od1_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od1_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od1_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od1_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od1_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od1_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od1_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od1_127 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem b6sh_07bbbba_od1_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6sh_07bbbba_pPos b6sh_07bbbba_pNeg b6sh_07bbbba_pPosCol b6sh_07bbbba_pNegCol
      82825 82832 223660 223670 160000 1
      48 1
      2 1 b6sh_07bbbba_od1_boxes = true :=
  b6sh_07bbbba_od1_ok_s0 <|
  b6sh_07bbbba_od1_ok_s1 <|
  b6sh_07bbbba_od1_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
