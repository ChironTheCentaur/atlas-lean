/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM4Lo13Core

/-!
# Mixed Even Chunk 2 for `[0.506,0.507]x[1.2475,1.255]` (`P46-C2b-7`)

Even spins `ℓ ∈ [4..4]` for `m4lo_13` (`Λ = 9`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m4lo_13_ev4_0 :
    m4lo_13_evBoxOk 4 ⟨160, 161, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m4lo_13_ev4_1 :
    m4lo_13_evBoxOk 4 ⟨161, 162, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_13_ev4_2 :
    m4lo_13_evBoxOk 4 ⟨81, 82, 16, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m4lo_13_ev4_3 :
    m4lo_13_evBoxOk 4 ⟨82, 83, 16, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m4lo_13_ev4_4 :
    m4lo_13_evBoxOk 4 ⟨83, 84, 16, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m4lo_13_ev4_5 :
    m4lo_13_evBoxOk 4 ⟨84, 85, 16, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m4lo_13_ev4_6 :
    m4lo_13_evBoxOk 4 ⟨85, 86, 16, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m4lo_13_ev4_7 :
    m4lo_13_evBoxOk 4 ⟨86, 87, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_13_ev4_8 :
    m4lo_13_evBoxOk 4 ⟨87, 88, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_13_ev4_9 :
    m4lo_13_evBoxOk 4 ⟨88, 89, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_13_ev4_10 :
    m4lo_13_evBoxOk 4 ⟨89, 90, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_13_ev4_11 :
    m4lo_13_evBoxOk 4 ⟨90, 91, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_13_ev4_12 :
    m4lo_13_evBoxOk 4 ⟨91, 92, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_13_ev4_13 :
    m4lo_13_evBoxOk 4 ⟨92, 93, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_13_ev4_14 :
    m4lo_13_evBoxOk 4 ⟨93, 94, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_13_ev4_15 :
    m4lo_13_evBoxOk 4 ⟨94, 95, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_13_ev4_16 :
    m4lo_13_evBoxOk 4 ⟨95, 96, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_13_ev4_17 :
    m4lo_13_evBoxOk 4 ⟨96, 97, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_13_ev4_18 :
    m4lo_13_evBoxOk 4 ⟨97, 98, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_13_ev4_19 :
    m4lo_13_evBoxOk 4 ⟨98, 99, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_13_ev4_20 :
    m4lo_13_evBoxOk 4 ⟨99, 100, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_13_ev4_21 :
    m4lo_13_evBoxOk 4 ⟨100, 101, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_13_ev4_22 :
    m4lo_13_evBoxOk 4 ⟨101, 102, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_13_ev4_23 :
    m4lo_13_evBoxOk 4 ⟨102, 103, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_13_ev4_24 :
    m4lo_13_evBoxOk 4 ⟨103, 104, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_13_ev4_25 :
    m4lo_13_evBoxOk 4 ⟨104, 105, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_13_ev4_26 :
    m4lo_13_evBoxOk 4 ⟨105, 106, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_13_ev4_27 :
    m4lo_13_evBoxOk 4 ⟨106, 107, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_13_ev4_28 :
    m4lo_13_evBoxOk 4 ⟨107, 108, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_13_ev4_29 :
    m4lo_13_evBoxOk 4 ⟨108, 109, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_13_ev4_30 :
    m4lo_13_evBoxOk 4 ⟨109, 110, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_13_ev4_31 :
    m4lo_13_evBoxOk 4 ⟨110, 111, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_13_ev4_32 :
    m4lo_13_evBoxOk 4 ⟨111, 112, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_13_ev4_33 :
    m4lo_13_evBoxOk 4 ⟨112, 113, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_13_ev4_34 :
    m4lo_13_evBoxOk 4 ⟨113, 114, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_13_ev4_35 :
    m4lo_13_evBoxOk 4 ⟨114, 115, 16, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m4lo_13_ev4_36 :
    m4lo_13_evBoxOk 4 ⟨115, 116, 16, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m4lo_13_ev4_37 :
    m4lo_13_evBoxOk 4 ⟨116, 117, 16, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m4lo_13_ev4_38 :
    m4lo_13_evBoxOk 4 ⟨117, 118, 16, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m4lo_13_ev4_39 :
    m4lo_13_evBoxOk 4 ⟨118, 119, 16, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m4lo_13_ev4_40 :
    m4lo_13_evBoxOk 4 ⟨238, 239, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_13_ev4_41 :
    m4lo_13_evBoxOk 4 ⟨239, 240, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_13_ev4_42 :
    m4lo_13_evBoxOk 4 ⟨240, 241, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_13_ev4_43 :
    m4lo_13_evBoxOk 4 ⟨241, 242, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_13_ev4_44 :
    m4lo_13_evBoxOk 4 ⟨242, 243, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_13_ev4_45 :
    m4lo_13_evBoxOk 4 ⟨243, 245, 32, 17, 6, 1⟩ = true := by
  decide +kernel
private theorem m4lo_13_ev4_46 :
    m4lo_13_evBoxOk 4 ⟨245, 247, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m4lo_13_ev4_47 :
    m4lo_13_evBoxOk 4 ⟨247, 249, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m4lo_13_ev4_48 :
    m4lo_13_evBoxOk 4 ⟨249, 251, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_13_ev4_49 :
    m4lo_13_evBoxOk 4 ⟨251, 253, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_13_ev4_50 :
    m4lo_13_evBoxOk 4 ⟨253, 255, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_13_ev4_51 :
    m4lo_13_evBoxOk 4 ⟨255, 257, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_13_ev4_52 :
    m4lo_13_evBoxOk 4 ⟨257, 259, 32, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_13_ev4_53 :
    m4lo_13_evBoxOk 4 ⟨259, 261, 32, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_13_ev4_54 :
    m4lo_13_evBoxOk 4 ⟨261, 263, 32, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_13_ev4_55 :
    m4lo_13_evBoxOk 4 ⟨263, 265, 32, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_13_ev4_56 :
    m4lo_13_evBoxOk 4 ⟨265, 267, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_13_ev4_57 :
    m4lo_13_evBoxOk 4 ⟨267, 269, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_13_ev4_58 :
    m4lo_13_evBoxOk 4 ⟨269, 273, 32, 16, 5, 1⟩ = true := by
  decide +kernel
private theorem m4lo_13_ev4_59 :
    m4lo_13_evBoxOk 4 ⟨273, 277, 32, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_13_ev4_60 :
    m4lo_13_evBoxOk 4 ⟨277, 281, 32, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_13_ev4_61 :
    m4lo_13_evBoxOk 4 ⟨281, 285, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_13_ev4_62 :
    m4lo_13_evBoxOk 4 ⟨285, 289, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_13_ev4_63 :
    m4lo_13_evBoxOk 4 ⟨289, 293, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_13_ev4_64 :
    m4lo_13_evBoxOk 4 ⟨293, 297, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_13_ev4_65 :
    m4lo_13_evBoxOk 4 ⟨297, 301, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_13_ev4_66 :
    m4lo_13_evBoxOk 4 ⟨301, 305, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_13_ev4_67 :
    m4lo_13_evBoxOk 4 ⟨305, 309, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_13_ev4_68 :
    m4lo_13_evBoxOk 4 ⟨309, 313, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_13_ev4_69 :
    m4lo_13_evBoxOk 4 ⟨313, 317, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_13_ev4_70 :
    m4lo_13_evBoxOk 4 ⟨317, 325, 32, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_13_ev4_71 :
    m4lo_13_evBoxOk 4 ⟨325, 333, 32, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_13_ev4_72 :
    m4lo_13_evBoxOk 4 ⟨333, 341, 32, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_13_ev4_73 :
    m4lo_13_evBoxOk 4 ⟨341, 349, 32, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_13_ev4_74 :
    m4lo_13_evBoxOk 4 ⟨349, 357, 32, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_13_ev4_75 :
    m4lo_13_evBoxOk 4 ⟨357, 365, 32, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_13_ev4_76 :
    m4lo_13_evBoxOk 4 ⟨365, 373, 32, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_13_ev4_77 :
    m4lo_13_evBoxOk 4 ⟨373, 381, 32, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_13_ev4_78 :
    m4lo_13_evBoxOk 4 ⟨381, 389, 32, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_13_ev4_79 :
    m4lo_13_evBoxOk 4 ⟨389, 397, 32, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_13_ev4_80 :
    m4lo_13_evBoxOk 4 ⟨397, 405, 32, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_13_ev4_81 :
    m4lo_13_evBoxOk 4 ⟨405, 413, 32, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_13_ev4_82 :
    m4lo_13_evBoxOk 4 ⟨413, 421, 32, 14, 2, 1⟩ = true := by
  decide +kernel
private theorem m4lo_13_ev4_83 :
    m4lo_13_evBoxOk 4 ⟨421, 429, 32, 14, 2, 1⟩ = true := by
  decide +kernel
private theorem m4lo_13_ev4_84 :
    m4lo_13_evBoxOk 4 ⟨429, 445, 32, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_13_ev4_85 :
    m4lo_13_evBoxOk 4 ⟨445, 461, 32, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_13_ev4_86 :
    m4lo_13_evBoxOk 4 ⟨461, 477, 32, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_13_ev4_87 :
    m4lo_13_evBoxOk 4 ⟨477, 493, 32, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_13_ev4_88 :
    m4lo_13_evBoxOk 4 ⟨493, 509, 32, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_13_ev4_89 :
    m4lo_13_evBoxOk 4 ⟨509, 525, 32, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem m4lo_13_ev4_90 :
    m4lo_13_evBoxOk 4 ⟨525, 541, 32, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m4lo_13_ev4_91 :
    m4lo_13_evBoxOk 4 ⟨541, 557, 32, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m4lo_13_ev4_92 :
    m4lo_13_evBoxOk 4 ⟨557, 573, 32, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m4lo_13_ev4_93 :
    m4lo_13_evBoxOk 4 ⟨573, 589, 32, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m4lo_13_ev4_94 :
    m4lo_13_evBoxOk 4 ⟨589, 605, 32, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem m4lo_13_ev4_95 :
    m4lo_13_evBoxOk 4 ⟨605, 621, 32, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem m4lo_13_ev4_96 :
    m4lo_13_evBoxOk 4 ⟨621, 637, 32, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem m4lo_13_ev4_97 :
    m4lo_13_evBoxOk 4 ⟨637, 653, 32, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem m4lo_13_ev4_98 :
    m4lo_13_evBoxOk 4 ⟨653, 669, 32, 10, 2, 0⟩ = true := by
  decide +kernel
private theorem m4lo_13_ev4_99 :
    m4lo_13_evBoxOk 4 ⟨669, 701, 32, 10, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_13_ev4_100 :
    m4lo_13_evBoxOk 4 ⟨701, 733, 32, 10, 4, 0⟩ = true := by
  decide +kernel
private theorem m4lo_13_ev4_101 :
    m4lo_13_evBoxOk 4 ⟨733, 765, 32, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m4lo_13_ev4_102 :
    m4lo_13_evBoxOk 4 ⟨765, 797, 32, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m4lo_13_ev4_103 :
    m4lo_13_evBoxOk 4 ⟨797, 829, 32, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m4lo_13_ev4_104 :
    m4lo_13_evBoxOk 4 ⟨829, 861, 32, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m4lo_13_ev4_105 :
    m4lo_13_evBoxOk 4 ⟨861, 893, 32, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m4lo_13_ev4_106 :
    m4lo_13_evBoxOk 4 ⟨893, 925, 32, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m4lo_13_ev4_107 :
    m4lo_13_evBoxOk 4 ⟨925, 957, 32, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem m4lo_13_ev4_108 :
    m4lo_13_evBoxOk 4 ⟨957, 989, 32, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem m4lo_13_ev4_109 :
    m4lo_13_evBoxOk 4 ⟨989, 1021, 32, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem m4lo_13_ev4_110 :
    m4lo_13_evBoxOk 4 ⟨1021, 1053, 32, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem m4lo_13_ev4_111 :
    m4lo_13_evBoxOk 4 ⟨1053, 1085, 32, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem m4lo_13_ev4_112 :
    m4lo_13_evBoxOk 4 ⟨1085, 1117, 32, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem m4lo_13_ev4_113 :
    m4lo_13_evBoxOk 4 ⟨1117, 1149, 32, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem m4lo_13_ev4_114 :
    m4lo_13_evBoxOk 4 ⟨1149, 1181, 32, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem m4lo_13_ev4_115 :
    m4lo_13_evBoxOk 4 ⟨1181, 1213, 32, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m4lo_13_ev4_116 :
    m4lo_13_evBoxOk 4 ⟨1213, 1277, 32, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m4lo_13_ev4_117 :
    m4lo_13_evBoxOk 4 ⟨1277, 1280, 32, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m4lo_13_ev4_ok_s0 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      m4lo_13_m11 m4lo_13_m12 m4lo_13_m22
      m4lo_13_m11Col m4lo_13_m12Col m4lo_13_m22Col
      m4lo_13_hsI m4lo_13_hσI m4lo_13_heI
      4 40 1
      277 32 rest = true) :
    checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      m4lo_13_m11 m4lo_13_m12 m4lo_13_m22
      m4lo_13_m11Col m4lo_13_m12Col m4lo_13_m22Col
      m4lo_13_hsI m4lo_13_hσI m4lo_13_heI
      4 40 1
      5 1 (m4lo_13_ev4_boxes_c0 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_13_ev4_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_13_ev4_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_13_ev4_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_13_ev4_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_13_ev4_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_13_ev4_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_13_ev4_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_13_ev4_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_13_ev4_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_13_ev4_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_13_ev4_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_13_ev4_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_13_ev4_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_13_ev4_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_13_ev4_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_13_ev4_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_13_ev4_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_13_ev4_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_13_ev4_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_13_ev4_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_13_ev4_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_13_ev4_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_13_ev4_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_13_ev4_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_13_ev4_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_13_ev4_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_13_ev4_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_13_ev4_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_13_ev4_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_13_ev4_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_13_ev4_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_13_ev4_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_13_ev4_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_13_ev4_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_13_ev4_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_13_ev4_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_13_ev4_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_13_ev4_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_13_ev4_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_13_ev4_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_13_ev4_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_13_ev4_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_13_ev4_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_13_ev4_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_13_ev4_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_13_ev4_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_13_ev4_46 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_13_ev4_47 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_13_ev4_48 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_13_ev4_49 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_13_ev4_50 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_13_ev4_51 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_13_ev4_52 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_13_ev4_53 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_13_ev4_54 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_13_ev4_55 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_13_ev4_56 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_13_ev4_57 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_13_ev4_58 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_13_ev4_59 <|
  hr
private theorem m4lo_13_ev4_ok_last :
    checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      m4lo_13_m11 m4lo_13_m12 m4lo_13_m22
      m4lo_13_m11Col m4lo_13_m12Col m4lo_13_m22Col
      m4lo_13_hsI m4lo_13_hσI m4lo_13_heI
      4 40 1
      277 32 m4lo_13_ev4_boxes_c1 = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_13_ev4_60 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_13_ev4_61 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_13_ev4_62 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_13_ev4_63 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_13_ev4_64 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_13_ev4_65 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_13_ev4_66 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_13_ev4_67 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_13_ev4_68 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_13_ev4_69 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_13_ev4_70 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_13_ev4_71 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_13_ev4_72 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_13_ev4_73 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_13_ev4_74 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_13_ev4_75 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_13_ev4_76 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_13_ev4_77 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_13_ev4_78 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_13_ev4_79 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_13_ev4_80 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_13_ev4_81 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_13_ev4_82 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_13_ev4_83 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_13_ev4_84 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_13_ev4_85 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_13_ev4_86 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_13_ev4_87 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_13_ev4_88 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_13_ev4_89 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_13_ev4_90 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_13_ev4_91 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_13_ev4_92 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_13_ev4_93 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_13_ev4_94 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_13_ev4_95 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_13_ev4_96 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_13_ev4_97 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_13_ev4_98 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_13_ev4_99 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_13_ev4_100 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_13_ev4_101 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_13_ev4_102 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_13_ev4_103 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_13_ev4_104 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_13_ev4_105 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_13_ev4_106 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_13_ev4_107 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_13_ev4_108 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_13_ev4_109 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_13_ev4_110 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_13_ev4_111 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_13_ev4_112 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_13_ev4_113 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_13_ev4_114 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_13_ev4_115 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_13_ev4_116 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_13_ev4_117 <|
  checkEvenSpinBoxesFast_nil (by decide)
theorem m4lo_13_ev4_ok :
    checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      m4lo_13_m11 m4lo_13_m12 m4lo_13_m22
      m4lo_13_m11Col m4lo_13_m12Col m4lo_13_m22Col
      m4lo_13_hsI m4lo_13_hσI m4lo_13_heI
      4 40 1
      5 1 m4lo_13_ev4_boxes = true :=
  m4lo_13_ev4_ok_s0 <|
  m4lo_13_ev4_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
