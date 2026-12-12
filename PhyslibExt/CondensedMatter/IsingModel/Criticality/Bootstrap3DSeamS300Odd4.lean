/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DSeamS300Core

/-!
# Mixed Odd Chunk 4 for `[0.515,0.5155]x[1.364688,1.36625]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [4..4]` for `sms3_00` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem sms3_00_od4_0 :
    sms3_00_odBoxOk 4
      ⟨40, 41, 8, 43, 12, 4, true⟩ = true := by
  decide +kernel
private theorem sms3_00_od4_1 :
    sms3_00_odBoxOk 4
      ⟨41, 42, 8, 43, 12, 1, true⟩ = true := by
  decide +kernel
private theorem sms3_00_od4_2 :
    sms3_00_odBoxOk 4
      ⟨42, 43, 8, 43, 11, 1, true⟩ = true := by
  decide +kernel
private theorem sms3_00_od4_3 :
    sms3_00_odBoxOk 4
      ⟨86, 87, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
private theorem sms3_00_od4_4 :
    sms3_00_odBoxOk 4
      ⟨87, 88, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
private theorem sms3_00_od4_5 :
    sms3_00_odBoxOk 4
      ⟨88, 89, 16, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od4_6 :
    sms3_00_odBoxOk 4
      ⟨89, 90, 16, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od4_7 :
    sms3_00_odBoxOk 4
      ⟨90, 91, 16, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od4_8 :
    sms3_00_odBoxOk 4
      ⟨91, 92, 16, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od4_9 :
    sms3_00_odBoxOk 4
      ⟨92, 93, 16, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od4_10 :
    sms3_00_odBoxOk 4
      ⟨186, 187, 32, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od4_11 :
    sms3_00_odBoxOk 4
      ⟨187, 188, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od4_12 :
    sms3_00_odBoxOk 4
      ⟨188, 189, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od4_13 :
    sms3_00_odBoxOk 4
      ⟨189, 190, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od4_14 :
    sms3_00_odBoxOk 4
      ⟨190, 191, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od4_15 :
    sms3_00_odBoxOk 4
      ⟨191, 192, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od4_16 :
    sms3_00_odBoxOk 4
      ⟨384, 385, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od4_17 :
    sms3_00_odBoxOk 4
      ⟨385, 386, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od4_18 :
    sms3_00_odBoxOk 4
      ⟨386, 387, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od4_19 :
    sms3_00_odBoxOk 4
      ⟨387, 388, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od4_20 :
    sms3_00_odBoxOk 4
      ⟨388, 389, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od4_21 :
    sms3_00_odBoxOk 4
      ⟨389, 390, 64, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od4_22 :
    sms3_00_odBoxOk 4
      ⟨390, 391, 64, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od4_23 :
    sms3_00_odBoxOk 4
      ⟨391, 392, 64, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od4_24 :
    sms3_00_odBoxOk 4
      ⟨392, 393, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od4_25 :
    sms3_00_odBoxOk 4
      ⟨393, 394, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od4_26 :
    sms3_00_odBoxOk 4
      ⟨394, 395, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od4_27 :
    sms3_00_odBoxOk 4
      ⟨395, 396, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od4_28 :
    sms3_00_odBoxOk 4
      ⟨198, 199, 32, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od4_29 :
    sms3_00_odBoxOk 4
      ⟨199, 200, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od4_30 :
    sms3_00_odBoxOk 4
      ⟨200, 201, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od4_31 :
    sms3_00_odBoxOk 4
      ⟨201, 202, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od4_32 :
    sms3_00_odBoxOk 4
      ⟨202, 203, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od4_33 :
    sms3_00_odBoxOk 4
      ⟨203, 204, 32, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od4_34 :
    sms3_00_odBoxOk 4
      ⟨102, 103, 16, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od4_35 :
    sms3_00_odBoxOk 4
      ⟨103, 104, 16, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od4_36 :
    sms3_00_odBoxOk 4
      ⟨104, 105, 16, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od4_37 :
    sms3_00_odBoxOk 4
      ⟨105, 106, 16, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od4_38 :
    sms3_00_odBoxOk 4
      ⟨106, 107, 16, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od4_39 :
    sms3_00_odBoxOk 4
      ⟨107, 108, 16, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od4_40 :
    sms3_00_odBoxOk 4
      ⟨108, 109, 16, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od4_41 :
    sms3_00_odBoxOk 4
      ⟨109, 110, 16, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od4_42 :
    sms3_00_odBoxOk 4
      ⟨110, 111, 16, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od4_43 :
    sms3_00_odBoxOk 4
      ⟨111, 112, 16, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od4_44 :
    sms3_00_odBoxOk 4
      ⟨112, 113, 16, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od4_45 :
    sms3_00_odBoxOk 4
      ⟨113, 115, 16, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od4_46 :
    sms3_00_odBoxOk 4
      ⟨115, 117, 16, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od4_47 :
    sms3_00_odBoxOk 4
      ⟨117, 119, 16, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od4_48 :
    sms3_00_odBoxOk 4
      ⟨119, 121, 16, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od4_49 :
    sms3_00_odBoxOk 4
      ⟨121, 123, 16, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od4_50 :
    sms3_00_odBoxOk 4
      ⟨123, 125, 16, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od4_51 :
    sms3_00_odBoxOk 4
      ⟨125, 127, 16, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od4_52 :
    sms3_00_odBoxOk 4
      ⟨127, 129, 16, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od4_53 :
    sms3_00_odBoxOk 4
      ⟨129, 131, 16, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od4_54 :
    sms3_00_odBoxOk 4
      ⟨131, 133, 16, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od4_55 :
    sms3_00_odBoxOk 4
      ⟨133, 135, 16, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od4_56 :
    sms3_00_odBoxOk 4
      ⟨135, 137, 16, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od4_57 :
    sms3_00_odBoxOk 4
      ⟨137, 139, 16, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od4_58 :
    sms3_00_odBoxOk 4
      ⟨139, 141, 16, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od4_59 :
    sms3_00_odBoxOk 4
      ⟨141, 143, 16, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od4_60 :
    sms3_00_odBoxOk 4
      ⟨143, 145, 16, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od4_61 :
    sms3_00_odBoxOk 4
      ⟨145, 147, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od4_62 :
    sms3_00_odBoxOk 4
      ⟨147, 149, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od4_63 :
    sms3_00_odBoxOk 4
      ⟨149, 151, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od4_64 :
    sms3_00_odBoxOk 4
      ⟨151, 153, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od4_65 :
    sms3_00_odBoxOk 4
      ⟨153, 155, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od4_66 :
    sms3_00_odBoxOk 4
      ⟨155, 157, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od4_67 :
    sms3_00_odBoxOk 4
      ⟨157, 159, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od4_68 :
    sms3_00_odBoxOk 4
      ⟨159, 161, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od4_69 :
    sms3_00_odBoxOk 4
      ⟨161, 163, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od4_70 :
    sms3_00_odBoxOk 4
      ⟨163, 165, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od4_71 :
    sms3_00_odBoxOk 4
      ⟨165, 167, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od4_72 :
    sms3_00_odBoxOk 4
      ⟨167, 169, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od4_73 :
    sms3_00_odBoxOk 4
      ⟨169, 171, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od4_74 :
    sms3_00_odBoxOk 4
      ⟨171, 173, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od4_75 :
    sms3_00_odBoxOk 4
      ⟨173, 175, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od4_76 :
    sms3_00_odBoxOk 4
      ⟨175, 177, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od4_77 :
    sms3_00_odBoxOk 4
      ⟨177, 179, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od4_78 :
    sms3_00_odBoxOk 4
      ⟨179, 181, 16, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od4_79 :
    sms3_00_odBoxOk 4
      ⟨181, 183, 16, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od4_80 :
    sms3_00_odBoxOk 4
      ⟨183, 185, 16, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od4_81 :
    sms3_00_odBoxOk 4
      ⟨185, 187, 16, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od4_82 :
    sms3_00_odBoxOk 4
      ⟨187, 189, 16, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od4_83 :
    sms3_00_odBoxOk 4
      ⟨189, 191, 16, 37, 5, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od4_84 :
    sms3_00_odBoxOk 4
      ⟨191, 195, 16, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od4_85 :
    sms3_00_odBoxOk 4
      ⟨195, 199, 16, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od4_86 :
    sms3_00_odBoxOk 4
      ⟨199, 203, 16, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od4_87 :
    sms3_00_odBoxOk 4
      ⟨203, 207, 16, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od4_88 :
    sms3_00_odBoxOk 4
      ⟨207, 211, 16, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od4_89 :
    sms3_00_odBoxOk 4
      ⟨211, 215, 16, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od4_90 :
    sms3_00_odBoxOk 4
      ⟨215, 219, 16, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od4_91 :
    sms3_00_odBoxOk 4
      ⟨219, 223, 16, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od4_92 :
    sms3_00_odBoxOk 4
      ⟨223, 227, 16, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od4_93 :
    sms3_00_odBoxOk 4
      ⟨227, 231, 16, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od4_94 :
    sms3_00_odBoxOk 4
      ⟨231, 235, 16, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od4_95 :
    sms3_00_odBoxOk 4
      ⟨235, 239, 16, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od4_96 :
    sms3_00_odBoxOk 4
      ⟨239, 243, 16, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od4_97 :
    sms3_00_odBoxOk 4
      ⟨243, 247, 16, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od4_98 :
    sms3_00_odBoxOk 4
      ⟨247, 255, 16, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od4_99 :
    sms3_00_odBoxOk 4
      ⟨255, 263, 16, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od4_100 :
    sms3_00_odBoxOk 4
      ⟨263, 271, 16, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od4_101 :
    sms3_00_odBoxOk 4
      ⟨271, 279, 16, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od4_102 :
    sms3_00_odBoxOk 4
      ⟨279, 287, 16, 31, 7, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od4_103 :
    sms3_00_odBoxOk 4
      ⟨287, 295, 16, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od4_104 :
    sms3_00_odBoxOk 4
      ⟨295, 303, 16, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od4_105 :
    sms3_00_odBoxOk 4
      ⟨303, 311, 16, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od4_106 :
    sms3_00_odBoxOk 4
      ⟨311, 319, 16, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od4_107 :
    sms3_00_odBoxOk 4
      ⟨319, 327, 16, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od4_108 :
    sms3_00_odBoxOk 4
      ⟨327, 335, 16, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od4_109 :
    sms3_00_odBoxOk 4
      ⟨335, 343, 16, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od4_110 :
    sms3_00_odBoxOk 4
      ⟨343, 351, 16, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od4_111 :
    sms3_00_odBoxOk 4
      ⟨351, 359, 16, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od4_112 :
    sms3_00_odBoxOk 4
      ⟨359, 375, 16, 26, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od4_113 :
    sms3_00_odBoxOk 4
      ⟨375, 391, 16, 25, 7, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od4_114 :
    sms3_00_odBoxOk 4
      ⟨391, 407, 16, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od4_115 :
    sms3_00_odBoxOk 4
      ⟨407, 423, 16, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od4_116 :
    sms3_00_odBoxOk 4
      ⟨423, 439, 16, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od4_117 :
    sms3_00_odBoxOk 4
      ⟨439, 455, 16, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od4_118 :
    sms3_00_odBoxOk 4
      ⟨455, 471, 16, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od4_119 :
    sms3_00_odBoxOk 4
      ⟨471, 487, 16, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od4_120 :
    sms3_00_odBoxOk 4
      ⟨487, 503, 16, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od4_121 :
    sms3_00_odBoxOk 4
      ⟨503, 519, 16, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od4_122 :
    sms3_00_odBoxOk 4
      ⟨519, 535, 16, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od4_123 :
    sms3_00_odBoxOk 4
      ⟨535, 551, 16, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od4_124 :
    sms3_00_odBoxOk 4
      ⟨551, 567, 16, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od4_125 :
    sms3_00_odBoxOk 4
      ⟨567, 583, 16, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od4_126 :
    sms3_00_odBoxOk 4
      ⟨583, 615, 16, 12, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od4_127 :
    sms3_00_odBoxOk 4
      ⟨615, 647, 16, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od4_128 :
    sms3_00_odBoxOk 4
      ⟨647, 679, 16, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od4_129 :
    sms3_00_odBoxOk 4
      ⟨679, 711, 16, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od4_130 :
    sms3_00_odBoxOk 4
      ⟨1422, 1479, 32, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od4_131 :
    sms3_00_odBoxOk 4
      ⟨1479, 1536, 32, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od4_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      sms3_00_pPos sms3_00_pNeg sms3_00_pPosCol sms3_00_pNegCol
      8240 8248 21835 21860 16000 4
      48 1
      143 16 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      sms3_00_pPos sms3_00_pNeg sms3_00_pPosCol sms3_00_pNegCol
      8240 8248 21835 21860 16000 4
      48 1
      5 1 (sms3_00_od4_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od4_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od4_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od4_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od4_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od4_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od4_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od4_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od4_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od4_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od4_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od4_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od4_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od4_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od4_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od4_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od4_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od4_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od4_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od4_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od4_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od4_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od4_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od4_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od4_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od4_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od4_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od4_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od4_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od4_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od4_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od4_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od4_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od4_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od4_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od4_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od4_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od4_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od4_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od4_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od4_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od4_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od4_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od4_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od4_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od4_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od4_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od4_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od4_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od4_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od4_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od4_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od4_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od4_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od4_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od4_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od4_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od4_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od4_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od4_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od4_59 <|
  hr
private theorem sms3_00_od4_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      sms3_00_pPos sms3_00_pNeg sms3_00_pPosCol sms3_00_pNegCol
      8240 8248 21835 21860 16000 4
      48 1
      487 16 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      sms3_00_pPos sms3_00_pNeg sms3_00_pPosCol sms3_00_pNegCol
      8240 8248 21835 21860 16000 4
      48 1
      143 16 (sms3_00_od4_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od4_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od4_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od4_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od4_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od4_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od4_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od4_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od4_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od4_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od4_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od4_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od4_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od4_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od4_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od4_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od4_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od4_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od4_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od4_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od4_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od4_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od4_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od4_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od4_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od4_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od4_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od4_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od4_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od4_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od4_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od4_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od4_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od4_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od4_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od4_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od4_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od4_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od4_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od4_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od4_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od4_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od4_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od4_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od4_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od4_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od4_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od4_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od4_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od4_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od4_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od4_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od4_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od4_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od4_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od4_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od4_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od4_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od4_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od4_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od4_119 <|
  hr
private theorem sms3_00_od4_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      sms3_00_pPos sms3_00_pNeg sms3_00_pPosCol sms3_00_pNegCol
      8240 8248 21835 21860 16000 4
      48 1
      487 16 sms3_00_od4_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od4_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od4_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od4_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od4_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od4_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od4_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od4_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od4_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od4_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od4_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od4_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od4_131 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem sms3_00_od4_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      sms3_00_pPos sms3_00_pNeg sms3_00_pPosCol sms3_00_pNegCol
      8240 8248 21835 21860 16000 4
      48 1
      5 1 sms3_00_od4_boxes = true :=
  sms3_00_od4_ok_s0 <|
  sms3_00_od4_ok_s1 <|
  sms3_00_od4_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
