/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS24Core

/-!
# Single Spin Chunk 8 for `[0.5048, 0.5051] x [1.19, inf)` (`P46-C2b-7`)

Even spins `ℓ ∈ [18..18]` for `ltS24` (`Λ = 15`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem ltS24_sp18_0 :
    ltS24_boxOk 18 ⟨1216, 1217, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp18_1 :
    ltS24_boxOk 18 ⟨1217, 1218, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp18_2 :
    ltS24_boxOk 18 ⟨1218, 1219, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp18_3 :
    ltS24_boxOk 18 ⟨1219, 1220, 64, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp18_4 :
    ltS24_boxOk 18 ⟨610, 611, 32, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp18_5 :
    ltS24_boxOk 18 ⟨611, 612, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp18_6 :
    ltS24_boxOk 18 ⟨612, 613, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp18_7 :
    ltS24_boxOk 18 ⟨613, 614, 32, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp18_8 :
    ltS24_boxOk 18 ⟨614, 615, 32, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp18_9 :
    ltS24_boxOk 18 ⟨615, 616, 32, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp18_10 :
    ltS24_boxOk 18 ⟨616, 617, 32, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp18_11 :
    ltS24_boxOk 18 ⟨617, 618, 32, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp18_12 :
    ltS24_boxOk 18 ⟨618, 619, 32, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp18_13 :
    ltS24_boxOk 18 ⟨619, 620, 32, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp18_14 :
    ltS24_boxOk 18 ⟨620, 621, 32, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp18_15 :
    ltS24_boxOk 18 ⟨621, 622, 32, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp18_16 :
    ltS24_boxOk 18 ⟨622, 623, 32, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp18_17 :
    ltS24_boxOk 18 ⟨623, 624, 32, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp18_18 :
    ltS24_boxOk 18 ⟨624, 625, 32, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp18_19 :
    ltS24_boxOk 18 ⟨625, 626, 32, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp18_20 :
    ltS24_boxOk 18 ⟨626, 627, 32, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp18_21 :
    ltS24_boxOk 18 ⟨627, 628, 32, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp18_22 :
    ltS24_boxOk 18 ⟨314, 315, 16, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp18_23 :
    ltS24_boxOk 18 ⟨315, 316, 16, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp18_24 :
    ltS24_boxOk 18 ⟨316, 317, 16, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp18_25 :
    ltS24_boxOk 18 ⟨317, 318, 16, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp18_26 :
    ltS24_boxOk 18 ⟨318, 319, 16, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp18_27 :
    ltS24_boxOk 18 ⟨319, 320, 16, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp18_28 :
    ltS24_boxOk 18 ⟨320, 321, 16, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp18_29 :
    ltS24_boxOk 18 ⟨321, 322, 16, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp18_30 :
    ltS24_boxOk 18 ⟨322, 323, 16, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp18_31 :
    ltS24_boxOk 18 ⟨323, 324, 16, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp18_32 :
    ltS24_boxOk 18 ⟨324, 325, 16, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp18_33 :
    ltS24_boxOk 18 ⟨325, 326, 16, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp18_34 :
    ltS24_boxOk 18 ⟨326, 327, 16, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp18_35 :
    ltS24_boxOk 18 ⟨327, 328, 16, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp18_36 :
    ltS24_boxOk 18 ⟨328, 329, 16, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp18_37 :
    ltS24_boxOk 18 ⟨329, 330, 16, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp18_38 :
    ltS24_boxOk 18 ⟨330, 331, 16, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp18_39 :
    ltS24_boxOk 18 ⟨331, 332, 16, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp18_40 :
    ltS24_boxOk 18 ⟨332, 333, 16, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp18_41 :
    ltS24_boxOk 18 ⟨333, 334, 16, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp18_42 :
    ltS24_boxOk 18 ⟨334, 335, 16, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp18_43 :
    ltS24_boxOk 18 ⟨335, 336, 16, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp18_44 :
    ltS24_boxOk 18 ⟨336, 337, 16, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp18_45 :
    ltS24_boxOk 18 ⟨337, 338, 16, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp18_46 :
    ltS24_boxOk 18 ⟨338, 339, 16, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp18_47 :
    ltS24_boxOk 18 ⟨339, 340, 16, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp18_48 :
    ltS24_boxOk 18 ⟨340, 341, 16, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp18_49 :
    ltS24_boxOk 18 ⟨341, 342, 16, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp18_50 :
    ltS24_boxOk 18 ⟨342, 343, 16, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp18_51 :
    ltS24_boxOk 18 ⟨343, 344, 16, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp18_52 :
    ltS24_boxOk 18 ⟨344, 345, 16, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp18_53 :
    ltS24_boxOk 18 ⟨345, 346, 16, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp18_54 :
    ltS24_boxOk 18 ⟨346, 347, 16, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp18_55 :
    ltS24_boxOk 18 ⟨347, 348, 16, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp18_56 :
    ltS24_boxOk 18 ⟨348, 349, 16, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp18_57 :
    ltS24_boxOk 18 ⟨349, 350, 16, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp18_58 :
    ltS24_boxOk 18 ⟨175, 176, 8, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp18_59 :
    ltS24_boxOk 18 ⟨176, 177, 8, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp18_60 :
    ltS24_boxOk 18 ⟨177, 178, 8, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp18_61 :
    ltS24_boxOk 18 ⟨178, 179, 8, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp18_62 :
    ltS24_boxOk 18 ⟨179, 180, 8, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp18_63 :
    ltS24_boxOk 18 ⟨180, 181, 8, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp18_64 :
    ltS24_boxOk 18 ⟨181, 182, 8, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp18_65 :
    ltS24_boxOk 18 ⟨182, 183, 8, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp18_66 :
    ltS24_boxOk 18 ⟨183, 184, 8, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp18_67 :
    ltS24_boxOk 18 ⟨184, 185, 8, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp18_68 :
    ltS24_boxOk 18 ⟨185, 186, 8, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp18_69 :
    ltS24_boxOk 18 ⟨186, 187, 8, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp18_70 :
    ltS24_boxOk 18 ⟨187, 188, 8, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp18_71 :
    ltS24_boxOk 18 ⟨188, 189, 8, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp18_72 :
    ltS24_boxOk 18 ⟨189, 190, 8, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp18_73 :
    ltS24_boxOk 18 ⟨190, 191, 8, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp18_74 :
    ltS24_boxOk 18 ⟨191, 192, 8, 19, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp18_75 :
    ltS24_boxOk 18 ⟨192, 193, 8, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp18_76 :
    ltS24_boxOk 18 ⟨193, 194, 8, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp18_77 :
    ltS24_boxOk 18 ⟨194, 195, 8, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp18_78 :
    ltS24_boxOk 18 ⟨195, 196, 8, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp18_79 :
    ltS24_boxOk 18 ⟨196, 197, 8, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp18_80 :
    ltS24_boxOk 18 ⟨197, 198, 8, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp18_81 :
    ltS24_boxOk 18 ⟨198, 199, 8, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp18_82 :
    ltS24_boxOk 18 ⟨199, 200, 8, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp18_83 :
    ltS24_boxOk 18 ⟨200, 201, 8, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp18_84 :
    ltS24_boxOk 18 ⟨201, 202, 8, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp18_85 :
    ltS24_boxOk 18 ⟨202, 203, 8, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp18_86 :
    ltS24_boxOk 18 ⟨203, 205, 8, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp18_87 :
    ltS24_boxOk 18 ⟨205, 207, 8, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp18_88 :
    ltS24_boxOk 18 ⟨207, 209, 8, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp18_89 :
    ltS24_boxOk 18 ⟨209, 211, 8, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp18_90 :
    ltS24_boxOk 18 ⟨211, 213, 8, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp18_91 :
    ltS24_boxOk 18 ⟨213, 215, 8, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp18_92 :
    ltS24_boxOk 18 ⟨215, 217, 8, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp18_93 :
    ltS24_boxOk 18 ⟨217, 219, 8, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp18_94 :
    ltS24_boxOk 18 ⟨219, 221, 8, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp18_95 :
    ltS24_boxOk 18 ⟨221, 223, 8, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp18_96 :
    ltS24_boxOk 18 ⟨223, 225, 8, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp18_97 :
    ltS24_boxOk 18 ⟨225, 227, 8, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp18_98 :
    ltS24_boxOk 18 ⟨227, 229, 8, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp18_99 :
    ltS24_boxOk 18 ⟨229, 231, 8, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp18_100 :
    ltS24_boxOk 18 ⟨231, 233, 8, 16, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS24_sp18_101 :
    ltS24_boxOk 18 ⟨233, 235, 8, 16, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS24_sp18_102 :
    ltS24_boxOk 18 ⟨235, 237, 8, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS24_sp18_103 :
    ltS24_boxOk 18 ⟨237, 239, 8, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS24_sp18_104 :
    ltS24_boxOk 18 ⟨239, 241, 8, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS24_sp18_105 :
    ltS24_boxOk 18 ⟨241, 243, 8, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS24_sp18_106 :
    ltS24_boxOk 18 ⟨243, 245, 8, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS24_sp18_107 :
    ltS24_boxOk 18 ⟨245, 247, 8, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS24_sp18_108 :
    ltS24_boxOk 18 ⟨247, 249, 8, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS24_sp18_109 :
    ltS24_boxOk 18 ⟨249, 253, 8, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp18_110 :
    ltS24_boxOk 18 ⟨253, 257, 8, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp18_111 :
    ltS24_boxOk 18 ⟨257, 261, 8, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp18_112 :
    ltS24_boxOk 18 ⟨261, 265, 8, 14, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS24_sp18_113 :
    ltS24_boxOk 18 ⟨265, 269, 8, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS24_sp18_114 :
    ltS24_boxOk 18 ⟨269, 273, 8, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS24_sp18_115 :
    ltS24_boxOk 18 ⟨273, 277, 8, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS24_sp18_116 :
    ltS24_boxOk 18 ⟨277, 281, 8, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS24_sp18_117 :
    ltS24_boxOk 18 ⟨281, 285, 8, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS24_sp18_118 :
    ltS24_boxOk 18 ⟨285, 289, 8, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS24_sp18_119 :
    ltS24_boxOk 18 ⟨289, 293, 8, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS24_sp18_120 :
    ltS24_boxOk 18 ⟨293, 297, 8, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS24_sp18_121 :
    ltS24_boxOk 18 ⟨297, 301, 8, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS24_sp18_122 :
    ltS24_boxOk 18 ⟨301, 305, 8, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS24_sp18_123 :
    ltS24_boxOk 18 ⟨305, 309, 8, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS24_sp18_124 :
    ltS24_boxOk 18 ⟨309, 313, 8, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS24_sp18_125 :
    ltS24_boxOk 18 ⟨313, 317, 8, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS24_sp18_126 :
    ltS24_boxOk 18 ⟨317, 321, 8, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS24_sp18_127 :
    ltS24_boxOk 18 ⟨321, 325, 8, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS24_sp18_128 :
    ltS24_boxOk 18 ⟨325, 329, 8, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS24_sp18_129 :
    ltS24_boxOk 18 ⟨329, 337, 8, 10, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp18_130 :
    ltS24_boxOk 18 ⟨337, 345, 8, 9, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS24_sp18_131 :
    ltS24_boxOk 18 ⟨345, 353, 8, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS24_sp18_132 :
    ltS24_boxOk 18 ⟨353, 361, 8, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS24_sp18_133 :
    ltS24_boxOk 18 ⟨361, 369, 8, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS24_sp18_134 :
    ltS24_boxOk 18 ⟨369, 377, 8, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS24_sp18_135 :
    ltS24_boxOk 18 ⟨377, 385, 8, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS24_sp18_136 :
    ltS24_boxOk 18 ⟨385, 393, 8, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS24_sp18_137 :
    ltS24_boxOk 18 ⟨393, 401, 8, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS24_sp18_138 :
    ltS24_boxOk 18 ⟨401, 409, 8, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS24_sp18_139 :
    ltS24_boxOk 18 ⟨409, 417, 8, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS24_sp18_140 :
    ltS24_boxOk 18 ⟨417, 425, 8, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS24_sp18_141 :
    ltS24_boxOk 18 ⟨425, 433, 8, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS24_sp18_142 :
    ltS24_boxOk 18 ⟨433, 441, 8, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS24_sp18_143 :
    ltS24_boxOk 18 ⟨441, 449, 8, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS24_sp18_144 :
    ltS24_boxOk 18 ⟨449, 457, 8, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS24_sp18_145 :
    ltS24_boxOk 18 ⟨457, 465, 8, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS24_sp18_146 :
    ltS24_boxOk 18 ⟨465, 480, 8, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp18_ok_s0 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS24_m11 ltS24_m11Col ltS24_hsI
      18 60 1
      177 8 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS24_m11 ltS24_m11Col ltS24_hsI
      18 60 1
      19 1 (ltS24_sp18_boxes_c0 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp18_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp18_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp18_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp18_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp18_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp18_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp18_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp18_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp18_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp18_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp18_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp18_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp18_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp18_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp18_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp18_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp18_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp18_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp18_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp18_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp18_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp18_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp18_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp18_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp18_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp18_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp18_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp18_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp18_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp18_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp18_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp18_31 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp18_32 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp18_33 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp18_34 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp18_35 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp18_36 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp18_37 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp18_38 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp18_39 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp18_40 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp18_41 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp18_42 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp18_43 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp18_44 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp18_45 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp18_46 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp18_47 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp18_48 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp18_49 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp18_50 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp18_51 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp18_52 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp18_53 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp18_54 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp18_55 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp18_56 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp18_57 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp18_58 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp18_59 <|
  hr
private theorem ltS24_sp18_ok_s1 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS24_m11 ltS24_m11Col ltS24_hsI
      18 60 1
      293 8 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS24_m11 ltS24_m11Col ltS24_hsI
      18 60 1
      177 8 (ltS24_sp18_boxes_c1 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp18_60 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp18_61 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp18_62 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp18_63 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp18_64 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp18_65 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp18_66 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp18_67 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp18_68 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp18_69 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp18_70 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp18_71 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp18_72 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp18_73 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp18_74 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp18_75 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp18_76 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp18_77 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp18_78 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp18_79 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp18_80 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp18_81 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp18_82 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp18_83 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp18_84 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp18_85 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp18_86 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp18_87 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp18_88 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp18_89 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp18_90 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp18_91 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp18_92 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp18_93 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp18_94 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp18_95 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp18_96 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp18_97 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp18_98 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp18_99 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp18_100 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp18_101 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp18_102 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp18_103 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp18_104 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp18_105 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp18_106 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp18_107 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp18_108 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp18_109 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp18_110 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp18_111 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp18_112 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp18_113 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp18_114 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp18_115 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp18_116 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp18_117 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp18_118 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp18_119 <|
  hr
private theorem ltS24_sp18_ok_last :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS24_m11 ltS24_m11Col ltS24_hsI
      18 60 1
      293 8 ltS24_sp18_boxes_c2 = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp18_120 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp18_121 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp18_122 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp18_123 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp18_124 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp18_125 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp18_126 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp18_127 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp18_128 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp18_129 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp18_130 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp18_131 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp18_132 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp18_133 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp18_134 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp18_135 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp18_136 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp18_137 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp18_138 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp18_139 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp18_140 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp18_141 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp18_142 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp18_143 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp18_144 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp18_145 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp18_146 <|
  checkSingleSpinBoxesFast_nil (by decide)
theorem ltS24_sp18_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS24_m11 ltS24_m11Col ltS24_hsI
      18 60 1
      19 1 ltS24_sp18_boxes = true :=
  ltS24_sp18_ok_s0 <|
  ltS24_sp18_ok_s1 <|
  ltS24_sp18_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
