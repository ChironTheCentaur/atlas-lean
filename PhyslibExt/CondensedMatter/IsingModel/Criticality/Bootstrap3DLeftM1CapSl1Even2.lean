/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM1CapSl1Core

/-!
# Mixed Even Continuum Chunk 2 for `[0.501828125, 0.501875] x [1.1055, 1.1205]` (`P46-C2b-7`)

Even spins `ℓ ∈ [4..4]` for `lm1CapSl1` (`Λ = 9`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem lm1CapSl1_ev4_0 :
    lm1CapSl1_evBoxOk 4 ⟨160, 161, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl1_ev4_1 :
    lm1CapSl1_evBoxOk 4 ⟨161, 163, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl1_ev4_2 :
    lm1CapSl1_evBoxOk 4 ⟨163, 165, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl1_ev4_3 :
    lm1CapSl1_evBoxOk 4 ⟨165, 167, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl1_ev4_4 :
    lm1CapSl1_evBoxOk 4 ⟨167, 169, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl1_ev4_5 :
    lm1CapSl1_evBoxOk 4 ⟨169, 171, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl1_ev4_6 :
    lm1CapSl1_evBoxOk 4 ⟨171, 173, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl1_ev4_7 :
    lm1CapSl1_evBoxOk 4 ⟨173, 175, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl1_ev4_8 :
    lm1CapSl1_evBoxOk 4 ⟨175, 177, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl1_ev4_9 :
    lm1CapSl1_evBoxOk 4 ⟨177, 179, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl1_ev4_10 :
    lm1CapSl1_evBoxOk 4 ⟨179, 181, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl1_ev4_11 :
    lm1CapSl1_evBoxOk 4 ⟨181, 183, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl1_ev4_12 :
    lm1CapSl1_evBoxOk 4 ⟨183, 185, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl1_ev4_13 :
    lm1CapSl1_evBoxOk 4 ⟨185, 187, 32, 18, 6, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl1_ev4_14 :
    lm1CapSl1_evBoxOk 4 ⟨187, 188, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl1_ev4_15 :
    lm1CapSl1_evBoxOk 4 ⟨188, 189, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl1_ev4_16 :
    lm1CapSl1_evBoxOk 4 ⟨189, 190, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl1_ev4_17 :
    lm1CapSl1_evBoxOk 4 ⟨190, 191, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl1_ev4_18 :
    lm1CapSl1_evBoxOk 4 ⟨191, 192, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl1_ev4_19 :
    lm1CapSl1_evBoxOk 4 ⟨192, 193, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl1_ev4_20 :
    lm1CapSl1_evBoxOk 4 ⟨193, 194, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl1_ev4_21 :
    lm1CapSl1_evBoxOk 4 ⟨194, 195, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl1_ev4_22 :
    lm1CapSl1_evBoxOk 4 ⟨195, 196, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl1_ev4_23 :
    lm1CapSl1_evBoxOk 4 ⟨196, 197, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl1_ev4_24 :
    lm1CapSl1_evBoxOk 4 ⟨197, 198, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl1_ev4_25 :
    lm1CapSl1_evBoxOk 4 ⟨198, 199, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl1_ev4_26 :
    lm1CapSl1_evBoxOk 4 ⟨199, 200, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl1_ev4_27 :
    lm1CapSl1_evBoxOk 4 ⟨200, 201, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl1_ev4_28 :
    lm1CapSl1_evBoxOk 4 ⟨201, 202, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl1_ev4_29 :
    lm1CapSl1_evBoxOk 4 ⟨202, 203, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl1_ev4_30 :
    lm1CapSl1_evBoxOk 4 ⟨203, 204, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl1_ev4_31 :
    lm1CapSl1_evBoxOk 4 ⟨204, 205, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl1_ev4_32 :
    lm1CapSl1_evBoxOk 4 ⟨205, 206, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl1_ev4_33 :
    lm1CapSl1_evBoxOk 4 ⟨206, 207, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl1_ev4_34 :
    lm1CapSl1_evBoxOk 4 ⟨207, 208, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl1_ev4_35 :
    lm1CapSl1_evBoxOk 4 ⟨208, 209, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl1_ev4_36 :
    lm1CapSl1_evBoxOk 4 ⟨209, 210, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl1_ev4_37 :
    lm1CapSl1_evBoxOk 4 ⟨210, 211, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl1_ev4_38 :
    lm1CapSl1_evBoxOk 4 ⟨211, 212, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl1_ev4_39 :
    lm1CapSl1_evBoxOk 4 ⟨212, 213, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl1_ev4_40 :
    lm1CapSl1_evBoxOk 4 ⟨213, 214, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl1_ev4_41 :
    lm1CapSl1_evBoxOk 4 ⟨214, 215, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl1_ev4_42 :
    lm1CapSl1_evBoxOk 4 ⟨215, 216, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl1_ev4_43 :
    lm1CapSl1_evBoxOk 4 ⟨216, 217, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl1_ev4_44 :
    lm1CapSl1_evBoxOk 4 ⟨217, 218, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl1_ev4_45 :
    lm1CapSl1_evBoxOk 4 ⟨218, 219, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl1_ev4_46 :
    lm1CapSl1_evBoxOk 4 ⟨219, 220, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl1_ev4_47 :
    lm1CapSl1_evBoxOk 4 ⟨220, 221, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl1_ev4_48 :
    lm1CapSl1_evBoxOk 4 ⟨221, 223, 32, 17, 6, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl1_ev4_49 :
    lm1CapSl1_evBoxOk 4 ⟨223, 225, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl1_ev4_50 :
    lm1CapSl1_evBoxOk 4 ⟨225, 227, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl1_ev4_51 :
    lm1CapSl1_evBoxOk 4 ⟨227, 229, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl1_ev4_52 :
    lm1CapSl1_evBoxOk 4 ⟨229, 231, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl1_ev4_53 :
    lm1CapSl1_evBoxOk 4 ⟨231, 233, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl1_ev4_54 :
    lm1CapSl1_evBoxOk 4 ⟨233, 235, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl1_ev4_55 :
    lm1CapSl1_evBoxOk 4 ⟨235, 237, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl1_ev4_56 :
    lm1CapSl1_evBoxOk 4 ⟨237, 239, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl1_ev4_57 :
    lm1CapSl1_evBoxOk 4 ⟨239, 241, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl1_ev4_58 :
    lm1CapSl1_evBoxOk 4 ⟨241, 243, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl1_ev4_59 :
    lm1CapSl1_evBoxOk 4 ⟨243, 245, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl1_ev4_60 :
    lm1CapSl1_evBoxOk 4 ⟨245, 247, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl1_ev4_61 :
    lm1CapSl1_evBoxOk 4 ⟨247, 249, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl1_ev4_62 :
    lm1CapSl1_evBoxOk 4 ⟨249, 251, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl1_ev4_63 :
    lm1CapSl1_evBoxOk 4 ⟨251, 253, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl1_ev4_64 :
    lm1CapSl1_evBoxOk 4 ⟨253, 255, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl1_ev4_65 :
    lm1CapSl1_evBoxOk 4 ⟨255, 257, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl1_ev4_66 :
    lm1CapSl1_evBoxOk 4 ⟨257, 259, 32, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl1_ev4_67 :
    lm1CapSl1_evBoxOk 4 ⟨259, 261, 32, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl1_ev4_68 :
    lm1CapSl1_evBoxOk 4 ⟨261, 263, 32, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl1_ev4_69 :
    lm1CapSl1_evBoxOk 4 ⟨263, 265, 32, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl1_ev4_70 :
    lm1CapSl1_evBoxOk 4 ⟨265, 267, 32, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl1_ev4_71 :
    lm1CapSl1_evBoxOk 4 ⟨267, 269, 32, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl1_ev4_72 :
    lm1CapSl1_evBoxOk 4 ⟨269, 271, 32, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl1_ev4_73 :
    lm1CapSl1_evBoxOk 4 ⟨271, 273, 32, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl1_ev4_74 :
    lm1CapSl1_evBoxOk 4 ⟨273, 275, 32, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl1_ev4_75 :
    lm1CapSl1_evBoxOk 4 ⟨275, 277, 32, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl1_ev4_76 :
    lm1CapSl1_evBoxOk 4 ⟨277, 281, 32, 16, 5, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl1_ev4_77 :
    lm1CapSl1_evBoxOk 4 ⟨281, 285, 32, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl1_ev4_78 :
    lm1CapSl1_evBoxOk 4 ⟨285, 289, 32, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl1_ev4_79 :
    lm1CapSl1_evBoxOk 4 ⟨289, 293, 32, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl1_ev4_80 :
    lm1CapSl1_evBoxOk 4 ⟨293, 297, 32, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl1_ev4_81 :
    lm1CapSl1_evBoxOk 4 ⟨297, 301, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl1_ev4_82 :
    lm1CapSl1_evBoxOk 4 ⟨301, 305, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl1_ev4_83 :
    lm1CapSl1_evBoxOk 4 ⟨305, 309, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl1_ev4_84 :
    lm1CapSl1_evBoxOk 4 ⟨309, 313, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl1_ev4_85 :
    lm1CapSl1_evBoxOk 4 ⟨313, 317, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl1_ev4_86 :
    lm1CapSl1_evBoxOk 4 ⟨317, 321, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl1_ev4_87 :
    lm1CapSl1_evBoxOk 4 ⟨321, 325, 32, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl1_ev4_88 :
    lm1CapSl1_evBoxOk 4 ⟨325, 329, 32, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl1_ev4_89 :
    lm1CapSl1_evBoxOk 4 ⟨329, 337, 32, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl1_ev4_90 :
    lm1CapSl1_evBoxOk 4 ⟨337, 345, 32, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl1_ev4_91 :
    lm1CapSl1_evBoxOk 4 ⟨345, 353, 32, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl1_ev4_92 :
    lm1CapSl1_evBoxOk 4 ⟨353, 361, 32, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl1_ev4_93 :
    lm1CapSl1_evBoxOk 4 ⟨361, 369, 32, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl1_ev4_94 :
    lm1CapSl1_evBoxOk 4 ⟨369, 377, 32, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl1_ev4_95 :
    lm1CapSl1_evBoxOk 4 ⟨377, 385, 32, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl1_ev4_96 :
    lm1CapSl1_evBoxOk 4 ⟨385, 393, 32, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl1_ev4_97 :
    lm1CapSl1_evBoxOk 4 ⟨393, 401, 32, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl1_ev4_98 :
    lm1CapSl1_evBoxOk 4 ⟨401, 409, 32, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl1_ev4_99 :
    lm1CapSl1_evBoxOk 4 ⟨409, 417, 32, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl1_ev4_100 :
    lm1CapSl1_evBoxOk 4 ⟨417, 425, 32, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl1_ev4_101 :
    lm1CapSl1_evBoxOk 4 ⟨425, 441, 32, 14, 5, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl1_ev4_102 :
    lm1CapSl1_evBoxOk 4 ⟨441, 457, 32, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl1_ev4_103 :
    lm1CapSl1_evBoxOk 4 ⟨457, 473, 32, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl1_ev4_104 :
    lm1CapSl1_evBoxOk 4 ⟨473, 489, 32, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl1_ev4_105 :
    lm1CapSl1_evBoxOk 4 ⟨489, 505, 32, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl1_ev4_106 :
    lm1CapSl1_evBoxOk 4 ⟨505, 521, 32, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl1_ev4_107 :
    lm1CapSl1_evBoxOk 4 ⟨521, 537, 32, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl1_ev4_108 :
    lm1CapSl1_evBoxOk 4 ⟨537, 553, 32, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl1_ev4_109 :
    lm1CapSl1_evBoxOk 4 ⟨553, 569, 32, 12, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl1_ev4_110 :
    lm1CapSl1_evBoxOk 4 ⟨569, 585, 32, 12, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl1_ev4_111 :
    lm1CapSl1_evBoxOk 4 ⟨585, 601, 32, 11, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl1_ev4_112 :
    lm1CapSl1_evBoxOk 4 ⟨601, 617, 32, 11, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl1_ev4_113 :
    lm1CapSl1_evBoxOk 4 ⟨617, 633, 32, 11, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl1_ev4_114 :
    lm1CapSl1_evBoxOk 4 ⟨633, 649, 32, 11, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl1_ev4_115 :
    lm1CapSl1_evBoxOk 4 ⟨649, 681, 32, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl1_ev4_116 :
    lm1CapSl1_evBoxOk 4 ⟨681, 713, 32, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl1_ev4_117 :
    lm1CapSl1_evBoxOk 4 ⟨713, 745, 32, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl1_ev4_118 :
    lm1CapSl1_evBoxOk 4 ⟨745, 777, 32, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl1_ev4_119 :
    lm1CapSl1_evBoxOk 4 ⟨777, 809, 32, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1CapSl1_ev4_120 :
    lm1CapSl1_evBoxOk 4 ⟨809, 841, 32, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1CapSl1_ev4_121 :
    lm1CapSl1_evBoxOk 4 ⟨841, 873, 32, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1CapSl1_ev4_122 :
    lm1CapSl1_evBoxOk 4 ⟨873, 905, 32, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1CapSl1_ev4_123 :
    lm1CapSl1_evBoxOk 4 ⟨905, 937, 32, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1CapSl1_ev4_124 :
    lm1CapSl1_evBoxOk 4 ⟨937, 969, 32, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem lm1CapSl1_ev4_125 :
    lm1CapSl1_evBoxOk 4 ⟨969, 1001, 32, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem lm1CapSl1_ev4_126 :
    lm1CapSl1_evBoxOk 4 ⟨1001, 1033, 32, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem lm1CapSl1_ev4_127 :
    lm1CapSl1_evBoxOk 4 ⟨1033, 1065, 32, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem lm1CapSl1_ev4_128 :
    lm1CapSl1_evBoxOk 4 ⟨1065, 1097, 32, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem lm1CapSl1_ev4_129 :
    lm1CapSl1_evBoxOk 4 ⟨1097, 1161, 32, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl1_ev4_130 :
    lm1CapSl1_evBoxOk 4 ⟨2322, 2441, 64, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm1CapSl1_ev4_131 :
    lm1CapSl1_evBoxOk 4 ⟨2441, 2560, 64, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem lm1CapSl1_ev4_ok_s0 {rest : List EvenFastBox}
    (hr :
      checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm1CapSl1_m11 lm1CapSl1_m12 lm1CapSl1_m22
      lm1CapSl1_m11Col lm1CapSl1_m12Col lm1CapSl1_m22Col
      lm1CapSl1_hsI lm1CapSl1_hσI lm1CapSl1_heI
      4 40 1
      245 32 rest = true) :
    checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm1CapSl1_m11 lm1CapSl1_m12 lm1CapSl1_m22
      lm1CapSl1_m11Col lm1CapSl1_m12Col lm1CapSl1_m22Col
      lm1CapSl1_hsI lm1CapSl1_hσI lm1CapSl1_heI
      4 40 1
      5 1 (lm1CapSl1_ev4_boxes_c0 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl1_ev4_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl1_ev4_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl1_ev4_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl1_ev4_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl1_ev4_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl1_ev4_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl1_ev4_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl1_ev4_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl1_ev4_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl1_ev4_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl1_ev4_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl1_ev4_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl1_ev4_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl1_ev4_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl1_ev4_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl1_ev4_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl1_ev4_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl1_ev4_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl1_ev4_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl1_ev4_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl1_ev4_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl1_ev4_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl1_ev4_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl1_ev4_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl1_ev4_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl1_ev4_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl1_ev4_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl1_ev4_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl1_ev4_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl1_ev4_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl1_ev4_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl1_ev4_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl1_ev4_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl1_ev4_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl1_ev4_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl1_ev4_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl1_ev4_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl1_ev4_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl1_ev4_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl1_ev4_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl1_ev4_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl1_ev4_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl1_ev4_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl1_ev4_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl1_ev4_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl1_ev4_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl1_ev4_46 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl1_ev4_47 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl1_ev4_48 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl1_ev4_49 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl1_ev4_50 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl1_ev4_51 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl1_ev4_52 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl1_ev4_53 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl1_ev4_54 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl1_ev4_55 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl1_ev4_56 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl1_ev4_57 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl1_ev4_58 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl1_ev4_59 <|
  hr
private theorem lm1CapSl1_ev4_ok_s1 {rest : List EvenFastBox}
    (hr :
      checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm1CapSl1_m11 lm1CapSl1_m12 lm1CapSl1_m22
      lm1CapSl1_m11Col lm1CapSl1_m12Col lm1CapSl1_m22Col
      lm1CapSl1_hsI lm1CapSl1_hσI lm1CapSl1_heI
      4 40 1
      809 32 rest = true) :
    checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm1CapSl1_m11 lm1CapSl1_m12 lm1CapSl1_m22
      lm1CapSl1_m11Col lm1CapSl1_m12Col lm1CapSl1_m22Col
      lm1CapSl1_hsI lm1CapSl1_hσI lm1CapSl1_heI
      4 40 1
      245 32 (lm1CapSl1_ev4_boxes_c1 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl1_ev4_60 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl1_ev4_61 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl1_ev4_62 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl1_ev4_63 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl1_ev4_64 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl1_ev4_65 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl1_ev4_66 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl1_ev4_67 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl1_ev4_68 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl1_ev4_69 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl1_ev4_70 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl1_ev4_71 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl1_ev4_72 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl1_ev4_73 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl1_ev4_74 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl1_ev4_75 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl1_ev4_76 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl1_ev4_77 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl1_ev4_78 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl1_ev4_79 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl1_ev4_80 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl1_ev4_81 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl1_ev4_82 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl1_ev4_83 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl1_ev4_84 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl1_ev4_85 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl1_ev4_86 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl1_ev4_87 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl1_ev4_88 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl1_ev4_89 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl1_ev4_90 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl1_ev4_91 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl1_ev4_92 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl1_ev4_93 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl1_ev4_94 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl1_ev4_95 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl1_ev4_96 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl1_ev4_97 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl1_ev4_98 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl1_ev4_99 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl1_ev4_100 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl1_ev4_101 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl1_ev4_102 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl1_ev4_103 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl1_ev4_104 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl1_ev4_105 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl1_ev4_106 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl1_ev4_107 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl1_ev4_108 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl1_ev4_109 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl1_ev4_110 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl1_ev4_111 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl1_ev4_112 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl1_ev4_113 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl1_ev4_114 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl1_ev4_115 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl1_ev4_116 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl1_ev4_117 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl1_ev4_118 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl1_ev4_119 <|
  hr
private theorem lm1CapSl1_ev4_ok_last :
    checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm1CapSl1_m11 lm1CapSl1_m12 lm1CapSl1_m22
      lm1CapSl1_m11Col lm1CapSl1_m12Col lm1CapSl1_m22Col
      lm1CapSl1_hsI lm1CapSl1_hσI lm1CapSl1_heI
      4 40 1
      809 32 lm1CapSl1_ev4_boxes_c2 = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl1_ev4_120 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl1_ev4_121 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl1_ev4_122 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl1_ev4_123 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl1_ev4_124 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl1_ev4_125 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl1_ev4_126 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl1_ev4_127 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl1_ev4_128 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl1_ev4_129 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl1_ev4_130 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl1_ev4_131 <|
  checkEvenSpinBoxesFast_nil (by decide)
theorem lm1CapSl1_ev4_ok :
    checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm1CapSl1_m11 lm1CapSl1_m12 lm1CapSl1_m22
      lm1CapSl1_m11Col lm1CapSl1_m12Col lm1CapSl1_m22Col
      lm1CapSl1_hsI lm1CapSl1_hσI lm1CapSl1_heI
      4 40 1
      5 1 lm1CapSl1_ev4_boxes = true :=
  lm1CapSl1_ev4_ok_s0 <|
  lm1CapSl1_ev4_ok_s1 <|
  lm1CapSl1_ev4_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
