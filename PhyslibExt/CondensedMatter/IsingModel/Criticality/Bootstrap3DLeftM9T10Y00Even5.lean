/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T10Y00Core

/-!
# Mixed Even Chunk 5 for `[0.51675,0.517]x[1.40225,1.4025]` (`P46-C2b-7`)

Even spins `ℓ ∈ [10..10]` for `m9t10y_00` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9t10y_00_ev10_0 :
    m9t10y_00_evBoxOk 10 ⟨352, 353, 32, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev10_1 :
    m9t10y_00_evBoxOk 10 ⟨353, 354, 32, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev10_2 :
    m9t10y_00_evBoxOk 10 ⟨177, 178, 16, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev10_3 :
    m9t10y_00_evBoxOk 10 ⟨178, 179, 16, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev10_4 :
    m9t10y_00_evBoxOk 10 ⟨179, 180, 16, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev10_5 :
    m9t10y_00_evBoxOk 10 ⟨180, 181, 16, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev10_6 :
    m9t10y_00_evBoxOk 10 ⟨181, 182, 16, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev10_7 :
    m9t10y_00_evBoxOk 10 ⟨182, 183, 16, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev10_8 :
    m9t10y_00_evBoxOk 10 ⟨183, 184, 16, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev10_9 :
    m9t10y_00_evBoxOk 10 ⟨184, 185, 16, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev10_10 :
    m9t10y_00_evBoxOk 10 ⟨185, 186, 16, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev10_11 :
    m9t10y_00_evBoxOk 10 ⟨186, 187, 16, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev10_12 :
    m9t10y_00_evBoxOk 10 ⟨187, 188, 16, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev10_13 :
    m9t10y_00_evBoxOk 10 ⟨188, 189, 16, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev10_14 :
    m9t10y_00_evBoxOk 10 ⟨189, 190, 16, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev10_15 :
    m9t10y_00_evBoxOk 10 ⟨190, 191, 16, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev10_16 :
    m9t10y_00_evBoxOk 10 ⟨191, 192, 16, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev10_17 :
    m9t10y_00_evBoxOk 10 ⟨192, 193, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev10_18 :
    m9t10y_00_evBoxOk 10 ⟨193, 194, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev10_19 :
    m9t10y_00_evBoxOk 10 ⟨194, 195, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev10_20 :
    m9t10y_00_evBoxOk 10 ⟨195, 196, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev10_21 :
    m9t10y_00_evBoxOk 10 ⟨196, 197, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev10_22 :
    m9t10y_00_evBoxOk 10 ⟨197, 199, 16, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev10_23 :
    m9t10y_00_evBoxOk 10 ⟨199, 201, 16, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev10_24 :
    m9t10y_00_evBoxOk 10 ⟨201, 203, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev10_25 :
    m9t10y_00_evBoxOk 10 ⟨203, 205, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev10_26 :
    m9t10y_00_evBoxOk 10 ⟨205, 207, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev10_27 :
    m9t10y_00_evBoxOk 10 ⟨207, 209, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev10_28 :
    m9t10y_00_evBoxOk 10 ⟨209, 211, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev10_29 :
    m9t10y_00_evBoxOk 10 ⟨211, 213, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev10_30 :
    m9t10y_00_evBoxOk 10 ⟨213, 215, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev10_31 :
    m9t10y_00_evBoxOk 10 ⟨215, 217, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev10_32 :
    m9t10y_00_evBoxOk 10 ⟨217, 219, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev10_33 :
    m9t10y_00_evBoxOk 10 ⟨219, 221, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev10_34 :
    m9t10y_00_evBoxOk 10 ⟨221, 223, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev10_35 :
    m9t10y_00_evBoxOk 10 ⟨223, 225, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev10_36 :
    m9t10y_00_evBoxOk 10 ⟨225, 227, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev10_37 :
    m9t10y_00_evBoxOk 10 ⟨227, 229, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev10_38 :
    m9t10y_00_evBoxOk 10 ⟨229, 231, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev10_39 :
    m9t10y_00_evBoxOk 10 ⟨231, 233, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev10_40 :
    m9t10y_00_evBoxOk 10 ⟨233, 235, 16, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev10_41 :
    m9t10y_00_evBoxOk 10 ⟨235, 237, 16, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev10_42 :
    m9t10y_00_evBoxOk 10 ⟨237, 239, 16, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev10_43 :
    m9t10y_00_evBoxOk 10 ⟨239, 241, 16, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev10_44 :
    m9t10y_00_evBoxOk 10 ⟨241, 243, 16, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev10_45 :
    m9t10y_00_evBoxOk 10 ⟨243, 245, 16, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev10_46 :
    m9t10y_00_evBoxOk 10 ⟨245, 247, 16, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev10_47 :
    m9t10y_00_evBoxOk 10 ⟨247, 249, 16, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev10_48 :
    m9t10y_00_evBoxOk 10 ⟨249, 251, 16, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev10_49 :
    m9t10y_00_evBoxOk 10 ⟨251, 253, 16, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev10_50 :
    m9t10y_00_evBoxOk 10 ⟨253, 255, 16, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev10_51 :
    m9t10y_00_evBoxOk 10 ⟨255, 257, 16, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev10_52 :
    m9t10y_00_evBoxOk 10 ⟨257, 261, 16, 16, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev10_53 :
    m9t10y_00_evBoxOk 10 ⟨261, 265, 16, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev10_54 :
    m9t10y_00_evBoxOk 10 ⟨265, 269, 16, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev10_55 :
    m9t10y_00_evBoxOk 10 ⟨269, 273, 16, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev10_56 :
    m9t10y_00_evBoxOk 10 ⟨273, 277, 16, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev10_57 :
    m9t10y_00_evBoxOk 10 ⟨277, 281, 16, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev10_58 :
    m9t10y_00_evBoxOk 10 ⟨281, 285, 16, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev10_59 :
    m9t10y_00_evBoxOk 10 ⟨285, 289, 16, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev10_60 :
    m9t10y_00_evBoxOk 10 ⟨289, 293, 16, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev10_61 :
    m9t10y_00_evBoxOk 10 ⟨293, 297, 16, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev10_62 :
    m9t10y_00_evBoxOk 10 ⟨297, 301, 16, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev10_63 :
    m9t10y_00_evBoxOk 10 ⟨301, 305, 16, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev10_64 :
    m9t10y_00_evBoxOk 10 ⟨305, 309, 16, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev10_65 :
    m9t10y_00_evBoxOk 10 ⟨309, 313, 16, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev10_66 :
    m9t10y_00_evBoxOk 10 ⟨313, 317, 16, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev10_67 :
    m9t10y_00_evBoxOk 10 ⟨317, 321, 16, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev10_68 :
    m9t10y_00_evBoxOk 10 ⟨321, 325, 16, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev10_69 :
    m9t10y_00_evBoxOk 10 ⟨325, 329, 16, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev10_70 :
    m9t10y_00_evBoxOk 10 ⟨329, 333, 16, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev10_71 :
    m9t10y_00_evBoxOk 10 ⟨333, 337, 16, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev10_72 :
    m9t10y_00_evBoxOk 10 ⟨337, 341, 16, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev10_73 :
    m9t10y_00_evBoxOk 10 ⟨341, 345, 16, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev10_74 :
    m9t10y_00_evBoxOk 10 ⟨345, 349, 16, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev10_75 :
    m9t10y_00_evBoxOk 10 ⟨349, 353, 16, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev10_76 :
    m9t10y_00_evBoxOk 10 ⟨353, 357, 16, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev10_77 :
    m9t10y_00_evBoxOk 10 ⟨357, 361, 16, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev10_78 :
    m9t10y_00_evBoxOk 10 ⟨361, 365, 16, 13, 4, 0⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev10_79 :
    m9t10y_00_evBoxOk 10 ⟨365, 373, 16, 13, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev10_80 :
    m9t10y_00_evBoxOk 10 ⟨373, 381, 16, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev10_81 :
    m9t10y_00_evBoxOk 10 ⟨381, 389, 16, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev10_82 :
    m9t10y_00_evBoxOk 10 ⟨389, 397, 16, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev10_83 :
    m9t10y_00_evBoxOk 10 ⟨397, 405, 16, 12, 4, 0⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev10_84 :
    m9t10y_00_evBoxOk 10 ⟨405, 413, 16, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev10_85 :
    m9t10y_00_evBoxOk 10 ⟨413, 421, 16, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev10_86 :
    m9t10y_00_evBoxOk 10 ⟨421, 429, 16, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev10_87 :
    m9t10y_00_evBoxOk 10 ⟨429, 437, 16, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev10_88 :
    m9t10y_00_evBoxOk 10 ⟨437, 445, 16, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev10_89 :
    m9t10y_00_evBoxOk 10 ⟨445, 453, 16, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev10_90 :
    m9t10y_00_evBoxOk 10 ⟨453, 461, 16, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev10_91 :
    m9t10y_00_evBoxOk 10 ⟨461, 469, 16, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev10_92 :
    m9t10y_00_evBoxOk 10 ⟨469, 477, 16, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev10_93 :
    m9t10y_00_evBoxOk 10 ⟨477, 485, 16, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev10_94 :
    m9t10y_00_evBoxOk 10 ⟨485, 493, 16, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev10_95 :
    m9t10y_00_evBoxOk 10 ⟨493, 501, 16, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev10_96 :
    m9t10y_00_evBoxOk 10 ⟨501, 509, 16, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev10_97 :
    m9t10y_00_evBoxOk 10 ⟨509, 525, 16, 9, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev10_98 :
    m9t10y_00_evBoxOk 10 ⟨525, 541, 16, 8, 4, 0⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev10_99 :
    m9t10y_00_evBoxOk 10 ⟨541, 557, 16, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev10_100 :
    m9t10y_00_evBoxOk 10 ⟨557, 573, 16, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev10_101 :
    m9t10y_00_evBoxOk 10 ⟨573, 589, 16, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev10_102 :
    m9t10y_00_evBoxOk 10 ⟨589, 605, 16, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev10_103 :
    m9t10y_00_evBoxOk 10 ⟨605, 621, 16, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev10_104 :
    m9t10y_00_evBoxOk 10 ⟨621, 637, 16, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev10_105 :
    m9t10y_00_evBoxOk 10 ⟨637, 653, 16, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev10_106 :
    m9t10y_00_evBoxOk 10 ⟨653, 669, 16, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev10_107 :
    m9t10y_00_evBoxOk 10 ⟨669, 685, 16, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev10_108 :
    m9t10y_00_evBoxOk 10 ⟨685, 701, 16, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev10_109 :
    m9t10y_00_evBoxOk 10 ⟨701, 717, 16, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev10_110 :
    m9t10y_00_evBoxOk 10 ⟨717, 733, 16, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev10_111 :
    m9t10y_00_evBoxOk 10 ⟨733, 749, 16, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev10_112 :
    m9t10y_00_evBoxOk 10 ⟨749, 768, 16, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev10_ok_s0 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t10y_00_m11 m9t10y_00_m12 m9t10y_00_m22
      m9t10y_00_m11Col m9t10y_00_m12Col m9t10y_00_m22Col
      m9t10y_00_hsI m9t10y_00_hσI m9t10y_00_heI
      10 48 1
      289 16 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t10y_00_m11 m9t10y_00_m12 m9t10y_00_m22
      m9t10y_00_m11Col m9t10y_00_m12Col m9t10y_00_m22Col
      m9t10y_00_hsI m9t10y_00_hσI m9t10y_00_heI
      10 48 1
      11 1 (m9t10y_00_ev10_boxes_c0 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev10_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev10_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev10_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev10_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev10_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev10_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev10_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev10_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev10_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev10_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev10_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev10_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev10_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev10_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev10_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev10_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev10_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev10_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev10_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev10_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev10_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev10_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev10_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev10_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev10_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev10_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev10_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev10_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev10_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev10_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev10_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev10_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev10_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev10_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev10_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev10_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev10_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev10_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev10_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev10_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev10_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev10_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev10_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev10_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev10_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev10_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev10_46 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev10_47 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev10_48 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev10_49 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev10_50 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev10_51 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev10_52 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev10_53 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev10_54 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev10_55 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev10_56 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev10_57 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev10_58 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev10_59 <|
  hr
private theorem m9t10y_00_ev10_ok_last :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t10y_00_m11 m9t10y_00_m12 m9t10y_00_m22
      m9t10y_00_m11Col m9t10y_00_m12Col m9t10y_00_m22Col
      m9t10y_00_hsI m9t10y_00_hσI m9t10y_00_heI
      10 48 1
      289 16 m9t10y_00_ev10_boxes_c1 = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev10_60 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev10_61 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev10_62 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev10_63 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev10_64 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev10_65 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev10_66 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev10_67 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev10_68 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev10_69 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev10_70 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev10_71 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev10_72 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev10_73 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev10_74 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev10_75 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev10_76 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev10_77 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev10_78 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev10_79 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev10_80 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev10_81 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev10_82 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev10_83 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev10_84 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev10_85 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev10_86 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev10_87 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev10_88 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev10_89 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev10_90 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev10_91 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev10_92 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev10_93 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev10_94 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev10_95 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev10_96 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev10_97 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev10_98 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev10_99 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev10_100 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev10_101 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev10_102 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev10_103 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev10_104 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev10_105 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev10_106 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev10_107 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev10_108 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev10_109 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev10_110 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev10_111 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev10_112 <|
  checkEvenSpinBoxesFast_nil (by decide)
theorem m9t10y_00_ev10_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t10y_00_m11 m9t10y_00_m12 m9t10y_00_m22
      m9t10y_00_m11Col m9t10y_00_m12Col m9t10y_00_m22Col
      m9t10y_00_hsI m9t10y_00_hσI m9t10y_00_heI
      10 48 1
      11 1 m9t10y_00_ev10_boxes = true :=
  m9t10y_00_ev10_ok_s0 <|
  m9t10y_00_ev10_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
