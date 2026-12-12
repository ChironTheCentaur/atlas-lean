/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T07P03bbbaCore

/-!
# Mixed Even Chunk 3 for `[0.51675,0.516875]x[1.39725,1.3975]` (`P46-C2b-7`)

Even spins `ℓ ∈ [6..6]` for `m9t07p_03bbba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9t07p_03bbba_ev6_0 :
    m9t07p_03bbba_evBoxOk 6 ⟨1792, 1793, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_ev6_1 :
    m9t07p_03bbba_evBoxOk 6 ⟨1793, 1794, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_ev6_2 :
    m9t07p_03bbba_evBoxOk 6 ⟨897, 898, 128, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_ev6_3 :
    m9t07p_03bbba_evBoxOk 6 ⟨898, 899, 128, 21, 8, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_ev6_4 :
    m9t07p_03bbba_evBoxOk 6 ⟨1798, 1799, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_ev6_5 :
    m9t07p_03bbba_evBoxOk 6 ⟨1799, 1800, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_ev6_6 :
    m9t07p_03bbba_evBoxOk 6 ⟨1800, 1801, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_ev6_7 :
    m9t07p_03bbba_evBoxOk 6 ⟨1801, 1802, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_ev6_8 :
    m9t07p_03bbba_evBoxOk 6 ⟨1802, 1803, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_ev6_9 :
    m9t07p_03bbba_evBoxOk 6 ⟨1803, 1804, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_ev6_10 :
    m9t07p_03bbba_evBoxOk 6 ⟨902, 903, 128, 21, 8, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_ev6_11 :
    m9t07p_03bbba_evBoxOk 6 ⟨903, 904, 128, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_ev6_12 :
    m9t07p_03bbba_evBoxOk 6 ⟨904, 905, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_ev6_13 :
    m9t07p_03bbba_evBoxOk 6 ⟨905, 906, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_ev6_14 :
    m9t07p_03bbba_evBoxOk 6 ⟨906, 907, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_ev6_15 :
    m9t07p_03bbba_evBoxOk 6 ⟨907, 908, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_ev6_16 :
    m9t07p_03bbba_evBoxOk 6 ⟨454, 455, 64, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_ev6_17 :
    m9t07p_03bbba_evBoxOk 6 ⟨455, 456, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_ev6_18 :
    m9t07p_03bbba_evBoxOk 6 ⟨456, 457, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_ev6_19 :
    m9t07p_03bbba_evBoxOk 6 ⟨457, 458, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_ev6_20 :
    m9t07p_03bbba_evBoxOk 6 ⟨458, 459, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_ev6_21 :
    m9t07p_03bbba_evBoxOk 6 ⟨459, 460, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_ev6_22 :
    m9t07p_03bbba_evBoxOk 6 ⟨460, 461, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_ev6_23 :
    m9t07p_03bbba_evBoxOk 6 ⟨461, 462, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_ev6_24 :
    m9t07p_03bbba_evBoxOk 6 ⟨462, 463, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_ev6_25 :
    m9t07p_03bbba_evBoxOk 6 ⟨463, 464, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_ev6_26 :
    m9t07p_03bbba_evBoxOk 6 ⟨232, 233, 32, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_ev6_27 :
    m9t07p_03bbba_evBoxOk 6 ⟨233, 234, 32, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_ev6_28 :
    m9t07p_03bbba_evBoxOk 6 ⟨234, 235, 32, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_ev6_29 :
    m9t07p_03bbba_evBoxOk 6 ⟨235, 236, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_ev6_30 :
    m9t07p_03bbba_evBoxOk 6 ⟨236, 237, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_ev6_31 :
    m9t07p_03bbba_evBoxOk 6 ⟨237, 238, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_ev6_32 :
    m9t07p_03bbba_evBoxOk 6 ⟨238, 239, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_ev6_33 :
    m9t07p_03bbba_evBoxOk 6 ⟨239, 240, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_ev6_34 :
    m9t07p_03bbba_evBoxOk 6 ⟨240, 241, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_ev6_35 :
    m9t07p_03bbba_evBoxOk 6 ⟨241, 242, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_ev6_36 :
    m9t07p_03bbba_evBoxOk 6 ⟨242, 243, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_ev6_37 :
    m9t07p_03bbba_evBoxOk 6 ⟨243, 244, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_ev6_38 :
    m9t07p_03bbba_evBoxOk 6 ⟨244, 245, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_ev6_39 :
    m9t07p_03bbba_evBoxOk 6 ⟨245, 246, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_ev6_40 :
    m9t07p_03bbba_evBoxOk 6 ⟨246, 247, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_ev6_41 :
    m9t07p_03bbba_evBoxOk 6 ⟨247, 248, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_ev6_42 :
    m9t07p_03bbba_evBoxOk 6 ⟨248, 249, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_ev6_43 :
    m9t07p_03bbba_evBoxOk 6 ⟨249, 250, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_ev6_44 :
    m9t07p_03bbba_evBoxOk 6 ⟨250, 251, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_ev6_45 :
    m9t07p_03bbba_evBoxOk 6 ⟨251, 252, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_ev6_46 :
    m9t07p_03bbba_evBoxOk 6 ⟨252, 253, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_ev6_47 :
    m9t07p_03bbba_evBoxOk 6 ⟨253, 254, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_ev6_48 :
    m9t07p_03bbba_evBoxOk 6 ⟨254, 255, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_ev6_49 :
    m9t07p_03bbba_evBoxOk 6 ⟨255, 256, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_ev6_50 :
    m9t07p_03bbba_evBoxOk 6 ⟨256, 257, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_ev6_51 :
    m9t07p_03bbba_evBoxOk 6 ⟨257, 258, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_ev6_52 :
    m9t07p_03bbba_evBoxOk 6 ⟨258, 259, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_ev6_53 :
    m9t07p_03bbba_evBoxOk 6 ⟨259, 260, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_ev6_54 :
    m9t07p_03bbba_evBoxOk 6 ⟨260, 261, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_ev6_55 :
    m9t07p_03bbba_evBoxOk 6 ⟨261, 262, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_ev6_56 :
    m9t07p_03bbba_evBoxOk 6 ⟨262, 263, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_ev6_57 :
    m9t07p_03bbba_evBoxOk 6 ⟨263, 264, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_ev6_58 :
    m9t07p_03bbba_evBoxOk 6 ⟨264, 265, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_ev6_59 :
    m9t07p_03bbba_evBoxOk 6 ⟨265, 266, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_ev6_60 :
    m9t07p_03bbba_evBoxOk 6 ⟨266, 267, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_ev6_61 :
    m9t07p_03bbba_evBoxOk 6 ⟨267, 268, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_ev6_62 :
    m9t07p_03bbba_evBoxOk 6 ⟨268, 269, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_ev6_63 :
    m9t07p_03bbba_evBoxOk 6 ⟨269, 270, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_ev6_64 :
    m9t07p_03bbba_evBoxOk 6 ⟨270, 271, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_ev6_65 :
    m9t07p_03bbba_evBoxOk 6 ⟨271, 272, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_ev6_66 :
    m9t07p_03bbba_evBoxOk 6 ⟨272, 273, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_ev6_67 :
    m9t07p_03bbba_evBoxOk 6 ⟨273, 274, 32, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_ev6_68 :
    m9t07p_03bbba_evBoxOk 6 ⟨274, 275, 32, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_ev6_69 :
    m9t07p_03bbba_evBoxOk 6 ⟨275, 276, 32, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_ev6_70 :
    m9t07p_03bbba_evBoxOk 6 ⟨276, 277, 32, 20, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_ev6_71 :
    m9t07p_03bbba_evBoxOk 6 ⟨554, 555, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_ev6_72 :
    m9t07p_03bbba_evBoxOk 6 ⟨555, 556, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_ev6_73 :
    m9t07p_03bbba_evBoxOk 6 ⟨556, 557, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_ev6_74 :
    m9t07p_03bbba_evBoxOk 6 ⟨557, 558, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_ev6_75 :
    m9t07p_03bbba_evBoxOk 6 ⟨558, 559, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_ev6_76 :
    m9t07p_03bbba_evBoxOk 6 ⟨559, 560, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_ev6_77 :
    m9t07p_03bbba_evBoxOk 6 ⟨560, 561, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_ev6_78 :
    m9t07p_03bbba_evBoxOk 6 ⟨561, 562, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_ev6_79 :
    m9t07p_03bbba_evBoxOk 6 ⟨562, 563, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_ev6_80 :
    m9t07p_03bbba_evBoxOk 6 ⟨563, 564, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_ev6_81 :
    m9t07p_03bbba_evBoxOk 6 ⟨564, 565, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_ev6_82 :
    m9t07p_03bbba_evBoxOk 6 ⟨565, 566, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_ev6_83 :
    m9t07p_03bbba_evBoxOk 6 ⟨566, 567, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_ev6_84 :
    m9t07p_03bbba_evBoxOk 6 ⟨567, 568, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_ev6_85 :
    m9t07p_03bbba_evBoxOk 6 ⟨568, 569, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_ev6_86 :
    m9t07p_03bbba_evBoxOk 6 ⟨569, 570, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_ev6_87 :
    m9t07p_03bbba_evBoxOk 6 ⟨570, 571, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_ev6_88 :
    m9t07p_03bbba_evBoxOk 6 ⟨571, 572, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_ev6_89 :
    m9t07p_03bbba_evBoxOk 6 ⟨572, 573, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_ev6_90 :
    m9t07p_03bbba_evBoxOk 6 ⟨573, 574, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_ev6_91 :
    m9t07p_03bbba_evBoxOk 6 ⟨574, 575, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_ev6_92 :
    m9t07p_03bbba_evBoxOk 6 ⟨575, 576, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_ev6_93 :
    m9t07p_03bbba_evBoxOk 6 ⟨576, 577, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_ev6_94 :
    m9t07p_03bbba_evBoxOk 6 ⟨577, 578, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_ev6_95 :
    m9t07p_03bbba_evBoxOk 6 ⟨578, 579, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_ev6_96 :
    m9t07p_03bbba_evBoxOk 6 ⟨579, 580, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_ev6_97 :
    m9t07p_03bbba_evBoxOk 6 ⟨580, 581, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_ev6_98 :
    m9t07p_03bbba_evBoxOk 6 ⟨581, 582, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_ev6_99 :
    m9t07p_03bbba_evBoxOk 6 ⟨582, 583, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_ev6_100 :
    m9t07p_03bbba_evBoxOk 6 ⟨583, 584, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_ev6_101 :
    m9t07p_03bbba_evBoxOk 6 ⟨584, 585, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_ev6_102 :
    m9t07p_03bbba_evBoxOk 6 ⟨585, 586, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_ev6_103 :
    m9t07p_03bbba_evBoxOk 6 ⟨586, 587, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_ev6_104 :
    m9t07p_03bbba_evBoxOk 6 ⟨587, 588, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_ev6_105 :
    m9t07p_03bbba_evBoxOk 6 ⟨588, 589, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_ev6_106 :
    m9t07p_03bbba_evBoxOk 6 ⟨589, 590, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_ev6_107 :
    m9t07p_03bbba_evBoxOk 6 ⟨590, 591, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_ev6_108 :
    m9t07p_03bbba_evBoxOk 6 ⟨591, 592, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_ev6_109 :
    m9t07p_03bbba_evBoxOk 6 ⟨592, 593, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_ev6_110 :
    m9t07p_03bbba_evBoxOk 6 ⟨593, 594, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_ev6_111 :
    m9t07p_03bbba_evBoxOk 6 ⟨594, 595, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_ev6_112 :
    m9t07p_03bbba_evBoxOk 6 ⟨595, 596, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_ev6_113 :
    m9t07p_03bbba_evBoxOk 6 ⟨596, 597, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_ev6_114 :
    m9t07p_03bbba_evBoxOk 6 ⟨597, 598, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_ev6_115 :
    m9t07p_03bbba_evBoxOk 6 ⟨598, 599, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_ev6_116 :
    m9t07p_03bbba_evBoxOk 6 ⟨599, 600, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_ev6_117 :
    m9t07p_03bbba_evBoxOk 6 ⟨600, 601, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_ev6_118 :
    m9t07p_03bbba_evBoxOk 6 ⟨601, 602, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_ev6_119 :
    m9t07p_03bbba_evBoxOk 6 ⟨301, 302, 32, 20, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_ev6_120 :
    m9t07p_03bbba_evBoxOk 6 ⟨302, 303, 32, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_ev6_121 :
    m9t07p_03bbba_evBoxOk 6 ⟨303, 304, 32, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_ev6_122 :
    m9t07p_03bbba_evBoxOk 6 ⟨304, 305, 32, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_ev6_123 :
    m9t07p_03bbba_evBoxOk 6 ⟨305, 306, 32, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_ev6_124 :
    m9t07p_03bbba_evBoxOk 6 ⟨306, 307, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_ev6_125 :
    m9t07p_03bbba_evBoxOk 6 ⟨307, 308, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_ev6_126 :
    m9t07p_03bbba_evBoxOk 6 ⟨308, 309, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_ev6_127 :
    m9t07p_03bbba_evBoxOk 6 ⟨309, 310, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_ev6_128 :
    m9t07p_03bbba_evBoxOk 6 ⟨310, 311, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_ev6_129 :
    m9t07p_03bbba_evBoxOk 6 ⟨311, 312, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_ev6_130 :
    m9t07p_03bbba_evBoxOk 6 ⟨312, 313, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_ev6_131 :
    m9t07p_03bbba_evBoxOk 6 ⟨313, 314, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_ev6_132 :
    m9t07p_03bbba_evBoxOk 6 ⟨314, 315, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_ev6_133 :
    m9t07p_03bbba_evBoxOk 6 ⟨315, 316, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_ev6_134 :
    m9t07p_03bbba_evBoxOk 6 ⟨316, 317, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_ev6_135 :
    m9t07p_03bbba_evBoxOk 6 ⟨317, 318, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_ev6_136 :
    m9t07p_03bbba_evBoxOk 6 ⟨318, 319, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_ev6_137 :
    m9t07p_03bbba_evBoxOk 6 ⟨319, 320, 32, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_ev6_138 :
    m9t07p_03bbba_evBoxOk 6 ⟨320, 321, 32, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_ev6_139 :
    m9t07p_03bbba_evBoxOk 6 ⟨321, 322, 32, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_ev6_140 :
    m9t07p_03bbba_evBoxOk 6 ⟨322, 323, 32, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_ev6_141 :
    m9t07p_03bbba_evBoxOk 6 ⟨323, 324, 32, 19, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_ev6_142 :
    m9t07p_03bbba_evBoxOk 6 ⟨648, 649, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_ev6_143 :
    m9t07p_03bbba_evBoxOk 6 ⟨649, 650, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_ev6_144 :
    m9t07p_03bbba_evBoxOk 6 ⟨650, 651, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_ev6_145 :
    m9t07p_03bbba_evBoxOk 6 ⟨651, 652, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_ev6_146 :
    m9t07p_03bbba_evBoxOk 6 ⟨652, 653, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_ev6_147 :
    m9t07p_03bbba_evBoxOk 6 ⟨653, 654, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_ev6_148 :
    m9t07p_03bbba_evBoxOk 6 ⟨654, 655, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_ev6_149 :
    m9t07p_03bbba_evBoxOk 6 ⟨655, 656, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_ev6_150 :
    m9t07p_03bbba_evBoxOk 6 ⟨656, 657, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_ev6_151 :
    m9t07p_03bbba_evBoxOk 6 ⟨657, 658, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_ev6_152 :
    m9t07p_03bbba_evBoxOk 6 ⟨658, 659, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_ev6_153 :
    m9t07p_03bbba_evBoxOk 6 ⟨659, 660, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_ev6_154 :
    m9t07p_03bbba_evBoxOk 6 ⟨660, 661, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_ev6_155 :
    m9t07p_03bbba_evBoxOk 6 ⟨661, 662, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_ev6_156 :
    m9t07p_03bbba_evBoxOk 6 ⟨662, 663, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_ev6_157 :
    m9t07p_03bbba_evBoxOk 6 ⟨663, 664, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_ev6_158 :
    m9t07p_03bbba_evBoxOk 6 ⟨664, 665, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_ev6_159 :
    m9t07p_03bbba_evBoxOk 6 ⟨665, 666, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_ev6_160 :
    m9t07p_03bbba_evBoxOk 6 ⟨666, 667, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_ev6_161 :
    m9t07p_03bbba_evBoxOk 6 ⟨667, 668, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_ev6_162 :
    m9t07p_03bbba_evBoxOk 6 ⟨668, 669, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_ev6_163 :
    m9t07p_03bbba_evBoxOk 6 ⟨669, 670, 64, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_ev6_164 :
    m9t07p_03bbba_evBoxOk 6 ⟨670, 671, 64, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_ev6_165 :
    m9t07p_03bbba_evBoxOk 6 ⟨671, 672, 64, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_ev6_166 :
    m9t07p_03bbba_evBoxOk 6 ⟨672, 673, 64, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_ev6_167 :
    m9t07p_03bbba_evBoxOk 6 ⟨673, 674, 64, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_ev6_168 :
    m9t07p_03bbba_evBoxOk 6 ⟨674, 675, 64, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_ev6_169 :
    m9t07p_03bbba_evBoxOk 6 ⟨675, 676, 64, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_ev6_170 :
    m9t07p_03bbba_evBoxOk 6 ⟨676, 677, 64, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_ev6_171 :
    m9t07p_03bbba_evBoxOk 6 ⟨677, 678, 64, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_ev6_172 :
    m9t07p_03bbba_evBoxOk 6 ⟨678, 679, 64, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_ev6_173 :
    m9t07p_03bbba_evBoxOk 6 ⟨679, 680, 64, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_ev6_174 :
    m9t07p_03bbba_evBoxOk 6 ⟨680, 681, 64, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_ev6_175 :
    m9t07p_03bbba_evBoxOk 6 ⟨681, 682, 64, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_ev6_176 :
    m9t07p_03bbba_evBoxOk 6 ⟨682, 683, 64, 19, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_ev6_177 :
    m9t07p_03bbba_evBoxOk 6 ⟨1366, 1367, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_ev6_178 :
    m9t07p_03bbba_evBoxOk 6 ⟨1367, 1368, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_ev6_179 :
    m9t07p_03bbba_evBoxOk 6 ⟨1368, 1369, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_ev6_180 :
    m9t07p_03bbba_evBoxOk 6 ⟨1369, 1370, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_ev6_181 :
    m9t07p_03bbba_evBoxOk 6 ⟨1370, 1371, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_ev6_182 :
    m9t07p_03bbba_evBoxOk 6 ⟨1371, 1372, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_ev6_183 :
    m9t07p_03bbba_evBoxOk 6 ⟨1372, 1373, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_ev6_184 :
    m9t07p_03bbba_evBoxOk 6 ⟨1373, 1374, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_ev6_185 :
    m9t07p_03bbba_evBoxOk 6 ⟨1374, 1375, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_ev6_186 :
    m9t07p_03bbba_evBoxOk 6 ⟨1375, 1376, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_ev6_187 :
    m9t07p_03bbba_evBoxOk 6 ⟨1376, 1377, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_ev6_188 :
    m9t07p_03bbba_evBoxOk 6 ⟨1377, 1378, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_ev6_189 :
    m9t07p_03bbba_evBoxOk 6 ⟨1378, 1379, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_ev6_190 :
    m9t07p_03bbba_evBoxOk 6 ⟨1379, 1380, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_ev6_191 :
    m9t07p_03bbba_evBoxOk 6 ⟨1380, 1381, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_ev6_192 :
    m9t07p_03bbba_evBoxOk 6 ⟨1381, 1382, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_ev6_193 :
    m9t07p_03bbba_evBoxOk 6 ⟨1382, 1383, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_ev6_194 :
    m9t07p_03bbba_evBoxOk 6 ⟨1383, 1384, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_ev6_195 :
    m9t07p_03bbba_evBoxOk 6 ⟨1384, 1385, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_ev6_196 :
    m9t07p_03bbba_evBoxOk 6 ⟨1385, 1386, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_ev6_197 :
    m9t07p_03bbba_evBoxOk 6 ⟨1386, 1387, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_ev6_198 :
    m9t07p_03bbba_evBoxOk 6 ⟨1387, 1388, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_ev6_199 :
    m9t07p_03bbba_evBoxOk 6 ⟨1388, 1389, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_ev6_200 :
    m9t07p_03bbba_evBoxOk 6 ⟨1389, 1390, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_ev6_201 :
    m9t07p_03bbba_evBoxOk 6 ⟨1390, 1391, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_ev6_202 :
    m9t07p_03bbba_evBoxOk 6 ⟨1391, 1392, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_ev6_203 :
    m9t07p_03bbba_evBoxOk 6 ⟨1392, 1393, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_ev6_204 :
    m9t07p_03bbba_evBoxOk 6 ⟨1393, 1394, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_ev6_205 :
    m9t07p_03bbba_evBoxOk 6 ⟨1394, 1395, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_ev6_206 :
    m9t07p_03bbba_evBoxOk 6 ⟨1395, 1396, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_ev6_207 :
    m9t07p_03bbba_evBoxOk 6 ⟨1396, 1397, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_ev6_208 :
    m9t07p_03bbba_evBoxOk 6 ⟨1397, 1398, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_ev6_209 :
    m9t07p_03bbba_evBoxOk 6 ⟨699, 700, 64, 19, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_ev6_210 :
    m9t07p_03bbba_evBoxOk 6 ⟨700, 701, 64, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_ev6_211 :
    m9t07p_03bbba_evBoxOk 6 ⟨701, 702, 64, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_ev6_212 :
    m9t07p_03bbba_evBoxOk 6 ⟨702, 703, 64, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_ev6_213 :
    m9t07p_03bbba_evBoxOk 6 ⟨703, 704, 64, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_ev6_214 :
    m9t07p_03bbba_evBoxOk 6 ⟨704, 705, 64, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_ev6_215 :
    m9t07p_03bbba_evBoxOk 6 ⟨705, 706, 64, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_ev6_216 :
    m9t07p_03bbba_evBoxOk 6 ⟨706, 707, 64, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_ev6_217 :
    m9t07p_03bbba_evBoxOk 6 ⟨707, 708, 64, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_ev6_218 :
    m9t07p_03bbba_evBoxOk 6 ⟨708, 709, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_ev6_219 :
    m9t07p_03bbba_evBoxOk 6 ⟨709, 710, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_ev6_220 :
    m9t07p_03bbba_evBoxOk 6 ⟨710, 711, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_ev6_221 :
    m9t07p_03bbba_evBoxOk 6 ⟨711, 712, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_ev6_222 :
    m9t07p_03bbba_evBoxOk 6 ⟨712, 713, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_ev6_223 :
    m9t07p_03bbba_evBoxOk 6 ⟨713, 714, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_ev6_224 :
    m9t07p_03bbba_evBoxOk 6 ⟨714, 715, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_ev6_225 :
    m9t07p_03bbba_evBoxOk 6 ⟨715, 716, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_ev6_226 :
    m9t07p_03bbba_evBoxOk 6 ⟨716, 717, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_ev6_227 :
    m9t07p_03bbba_evBoxOk 6 ⟨717, 718, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_ev6_228 :
    m9t07p_03bbba_evBoxOk 6 ⟨718, 719, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_ev6_229 :
    m9t07p_03bbba_evBoxOk 6 ⟨719, 720, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_ev6_230 :
    m9t07p_03bbba_evBoxOk 6 ⟨720, 721, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_ev6_231 :
    m9t07p_03bbba_evBoxOk 6 ⟨721, 722, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_ev6_232 :
    m9t07p_03bbba_evBoxOk 6 ⟨722, 723, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_ev6_233 :
    m9t07p_03bbba_evBoxOk 6 ⟨723, 724, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_ev6_234 :
    m9t07p_03bbba_evBoxOk 6 ⟨724, 725, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_ev6_235 :
    m9t07p_03bbba_evBoxOk 6 ⟨725, 727, 64, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_ev6_236 :
    m9t07p_03bbba_evBoxOk 6 ⟨727, 729, 64, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_ev6_237 :
    m9t07p_03bbba_evBoxOk 6 ⟨729, 731, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_ev6_238 :
    m9t07p_03bbba_evBoxOk 6 ⟨731, 733, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_ev6_239 :
    m9t07p_03bbba_evBoxOk 6 ⟨733, 735, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_ev6_240 :
    m9t07p_03bbba_evBoxOk 6 ⟨735, 737, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_ev6_241 :
    m9t07p_03bbba_evBoxOk 6 ⟨737, 739, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_ev6_242 :
    m9t07p_03bbba_evBoxOk 6 ⟨739, 741, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_ev6_243 :
    m9t07p_03bbba_evBoxOk 6 ⟨741, 743, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_ev6_244 :
    m9t07p_03bbba_evBoxOk 6 ⟨743, 745, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_ev6_245 :
    m9t07p_03bbba_evBoxOk 6 ⟨745, 747, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_ev6_246 :
    m9t07p_03bbba_evBoxOk 6 ⟨747, 749, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_ev6_247 :
    m9t07p_03bbba_evBoxOk 6 ⟨749, 751, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_ev6_248 :
    m9t07p_03bbba_evBoxOk 6 ⟨751, 753, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_ev6_249 :
    m9t07p_03bbba_evBoxOk 6 ⟨753, 755, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_ev6_250 :
    m9t07p_03bbba_evBoxOk 6 ⟨755, 757, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_ev6_251 :
    m9t07p_03bbba_evBoxOk 6 ⟨757, 759, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_ev6_252 :
    m9t07p_03bbba_evBoxOk 6 ⟨759, 761, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_ev6_253 :
    m9t07p_03bbba_evBoxOk 6 ⟨761, 763, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_ev6_254 :
    m9t07p_03bbba_evBoxOk 6 ⟨763, 765, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_ev6_255 :
    m9t07p_03bbba_evBoxOk 6 ⟨765, 767, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_ev6_256 :
    m9t07p_03bbba_evBoxOk 6 ⟨767, 769, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_ev6_257 :
    m9t07p_03bbba_evBoxOk 6 ⟨769, 773, 64, 18, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_ev6_258 :
    m9t07p_03bbba_evBoxOk 6 ⟨773, 777, 64, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_ev6_259 :
    m9t07p_03bbba_evBoxOk 6 ⟨777, 781, 64, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_ev6_260 :
    m9t07p_03bbba_evBoxOk 6 ⟨781, 785, 64, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_ev6_261 :
    m9t07p_03bbba_evBoxOk 6 ⟨785, 789, 64, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_ev6_262 :
    m9t07p_03bbba_evBoxOk 6 ⟨789, 793, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_ev6_263 :
    m9t07p_03bbba_evBoxOk 6 ⟨793, 797, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_ev6_264 :
    m9t07p_03bbba_evBoxOk 6 ⟨797, 801, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_ev6_265 :
    m9t07p_03bbba_evBoxOk 6 ⟨801, 805, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_ev6_266 :
    m9t07p_03bbba_evBoxOk 6 ⟨805, 809, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_ev6_267 :
    m9t07p_03bbba_evBoxOk 6 ⟨809, 813, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_ev6_268 :
    m9t07p_03bbba_evBoxOk 6 ⟨813, 817, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_ev6_269 :
    m9t07p_03bbba_evBoxOk 6 ⟨817, 821, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_ev6_270 :
    m9t07p_03bbba_evBoxOk 6 ⟨821, 825, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_ev6_271 :
    m9t07p_03bbba_evBoxOk 6 ⟨825, 829, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_ev6_272 :
    m9t07p_03bbba_evBoxOk 6 ⟨829, 833, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_ev6_273 :
    m9t07p_03bbba_evBoxOk 6 ⟨833, 837, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_ev6_274 :
    m9t07p_03bbba_evBoxOk 6 ⟨837, 841, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_ev6_275 :
    m9t07p_03bbba_evBoxOk 6 ⟨841, 845, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_ev6_276 :
    m9t07p_03bbba_evBoxOk 6 ⟨845, 853, 64, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_ev6_277 :
    m9t07p_03bbba_evBoxOk 6 ⟨853, 861, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_ev6_278 :
    m9t07p_03bbba_evBoxOk 6 ⟨861, 869, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_ev6_279 :
    m9t07p_03bbba_evBoxOk 6 ⟨869, 877, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_ev6_280 :
    m9t07p_03bbba_evBoxOk 6 ⟨877, 885, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_ev6_281 :
    m9t07p_03bbba_evBoxOk 6 ⟨885, 893, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_ev6_282 :
    m9t07p_03bbba_evBoxOk 6 ⟨893, 901, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_ev6_283 :
    m9t07p_03bbba_evBoxOk 6 ⟨901, 909, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_ev6_284 :
    m9t07p_03bbba_evBoxOk 6 ⟨909, 917, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_ev6_285 :
    m9t07p_03bbba_evBoxOk 6 ⟨917, 925, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_ev6_286 :
    m9t07p_03bbba_evBoxOk 6 ⟨925, 933, 64, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_ev6_287 :
    m9t07p_03bbba_evBoxOk 6 ⟨933, 941, 64, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_ev6_288 :
    m9t07p_03bbba_evBoxOk 6 ⟨941, 949, 64, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_ev6_289 :
    m9t07p_03bbba_evBoxOk 6 ⟨949, 957, 64, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_ev6_290 :
    m9t07p_03bbba_evBoxOk 6 ⟨957, 965, 64, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_ev6_291 :
    m9t07p_03bbba_evBoxOk 6 ⟨965, 981, 64, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_ev6_292 :
    m9t07p_03bbba_evBoxOk 6 ⟨981, 997, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_ev6_293 :
    m9t07p_03bbba_evBoxOk 6 ⟨997, 1013, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_ev6_294 :
    m9t07p_03bbba_evBoxOk 6 ⟨1013, 1029, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_ev6_295 :
    m9t07p_03bbba_evBoxOk 6 ⟨1029, 1045, 64, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_ev6_296 :
    m9t07p_03bbba_evBoxOk 6 ⟨1045, 1061, 64, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_ev6_297 :
    m9t07p_03bbba_evBoxOk 6 ⟨1061, 1077, 64, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_ev6_298 :
    m9t07p_03bbba_evBoxOk 6 ⟨1077, 1093, 64, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_ev6_299 :
    m9t07p_03bbba_evBoxOk 6 ⟨1093, 1109, 64, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_ev6_300 :
    m9t07p_03bbba_evBoxOk 6 ⟨1109, 1125, 64, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_ev6_301 :
    m9t07p_03bbba_evBoxOk 6 ⟨1125, 1141, 64, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_ev6_302 :
    m9t07p_03bbba_evBoxOk 6 ⟨1141, 1157, 64, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_ev6_303 :
    m9t07p_03bbba_evBoxOk 6 ⟨1157, 1173, 64, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_ev6_304 :
    m9t07p_03bbba_evBoxOk 6 ⟨1173, 1205, 64, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_ev6_305 :
    m9t07p_03bbba_evBoxOk 6 ⟨1205, 1237, 64, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_ev6_306 :
    m9t07p_03bbba_evBoxOk 6 ⟨1237, 1269, 64, 15, 4, 0⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_ev6_307 :
    m9t07p_03bbba_evBoxOk 6 ⟨1269, 1301, 64, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_ev6_308 :
    m9t07p_03bbba_evBoxOk 6 ⟨1301, 1333, 64, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_ev6_309 :
    m9t07p_03bbba_evBoxOk 6 ⟨1333, 1365, 64, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_ev6_310 :
    m9t07p_03bbba_evBoxOk 6 ⟨1365, 1397, 64, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_ev6_311 :
    m9t07p_03bbba_evBoxOk 6 ⟨1397, 1429, 64, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_ev6_312 :
    m9t07p_03bbba_evBoxOk 6 ⟨1429, 1461, 64, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_ev6_313 :
    m9t07p_03bbba_evBoxOk 6 ⟨1461, 1493, 64, 13, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_ev6_314 :
    m9t07p_03bbba_evBoxOk 6 ⟨1493, 1525, 64, 13, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_ev6_315 :
    m9t07p_03bbba_evBoxOk 6 ⟨1525, 1589, 64, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_ev6_316 :
    m9t07p_03bbba_evBoxOk 6 ⟨1589, 1653, 64, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_ev6_317 :
    m9t07p_03bbba_evBoxOk 6 ⟨1653, 1717, 64, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_ev6_318 :
    m9t07p_03bbba_evBoxOk 6 ⟨1717, 1781, 64, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_ev6_319 :
    m9t07p_03bbba_evBoxOk 6 ⟨1781, 1845, 64, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_ev6_320 :
    m9t07p_03bbba_evBoxOk 6 ⟨1845, 1909, 64, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_ev6_321 :
    m9t07p_03bbba_evBoxOk 6 ⟨1909, 1973, 64, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_ev6_322 :
    m9t07p_03bbba_evBoxOk 6 ⟨1973, 2037, 64, 9, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_ev6_323 :
    m9t07p_03bbba_evBoxOk 6 ⟨2037, 2101, 64, 9, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_ev6_324 :
    m9t07p_03bbba_evBoxOk 6 ⟨2101, 2165, 64, 8, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_ev6_325 :
    m9t07p_03bbba_evBoxOk 6 ⟨2165, 2229, 64, 8, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_ev6_326 :
    m9t07p_03bbba_evBoxOk 6 ⟨2229, 2293, 64, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_ev6_327 :
    m9t07p_03bbba_evBoxOk 6 ⟨2293, 2357, 64, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_ev6_328 :
    m9t07p_03bbba_evBoxOk 6 ⟨2357, 2421, 64, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_ev6_329 :
    m9t07p_03bbba_evBoxOk 6 ⟨2421, 2485, 64, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_ev6_330 :
    m9t07p_03bbba_evBoxOk 6 ⟨2485, 2549, 64, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_ev6_331 :
    m9t07p_03bbba_evBoxOk 6 ⟨2549, 2677, 64, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_ev6_332 :
    m9t07p_03bbba_evBoxOk 6 ⟨2677, 2805, 64, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_ev6_333 :
    m9t07p_03bbba_evBoxOk 6 ⟨2805, 2933, 64, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_ev6_334 :
    m9t07p_03bbba_evBoxOk 6 ⟨2933, 3072, 64, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_ev6_ok_s0 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07p_03bbba_m11 m9t07p_03bbba_m12 m9t07p_03bbba_m22
      m9t07p_03bbba_m11Col m9t07p_03bbba_m12Col m9t07p_03bbba_m22Col
      m9t07p_03bbba_hsI m9t07p_03bbba_hσI m9t07p_03bbba_heI
      6 48 1
      266 32 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07p_03bbba_m11 m9t07p_03bbba_m12 m9t07p_03bbba_m22
      m9t07p_03bbba_m11Col m9t07p_03bbba_m12Col m9t07p_03bbba_m22Col
      m9t07p_03bbba_hsI m9t07p_03bbba_hσI m9t07p_03bbba_heI
      6 48 1
      7 1 (m9t07p_03bbba_ev6_boxes_c0 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_ev6_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_ev6_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_ev6_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_ev6_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_ev6_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_ev6_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_ev6_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_ev6_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_ev6_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_ev6_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_ev6_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_ev6_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_ev6_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_ev6_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_ev6_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_ev6_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_ev6_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_ev6_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_ev6_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_ev6_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_ev6_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_ev6_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_ev6_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_ev6_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_ev6_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_ev6_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_ev6_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_ev6_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_ev6_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_ev6_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_ev6_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_ev6_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_ev6_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_ev6_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_ev6_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_ev6_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_ev6_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_ev6_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_ev6_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_ev6_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_ev6_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_ev6_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_ev6_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_ev6_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_ev6_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_ev6_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_ev6_46 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_ev6_47 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_ev6_48 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_ev6_49 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_ev6_50 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_ev6_51 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_ev6_52 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_ev6_53 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_ev6_54 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_ev6_55 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_ev6_56 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_ev6_57 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_ev6_58 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_ev6_59 <|
  hr
private theorem m9t07p_03bbba_ev6_ok_s1 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07p_03bbba_m11 m9t07p_03bbba_m12 m9t07p_03bbba_m22
      m9t07p_03bbba_m11Col m9t07p_03bbba_m12Col m9t07p_03bbba_m22Col
      m9t07p_03bbba_hsI m9t07p_03bbba_hσI m9t07p_03bbba_heI
      6 48 1
      302 32 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07p_03bbba_m11 m9t07p_03bbba_m12 m9t07p_03bbba_m22
      m9t07p_03bbba_m11Col m9t07p_03bbba_m12Col m9t07p_03bbba_m22Col
      m9t07p_03bbba_hsI m9t07p_03bbba_hσI m9t07p_03bbba_heI
      6 48 1
      266 32 (m9t07p_03bbba_ev6_boxes_c1 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_ev6_60 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_ev6_61 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_ev6_62 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_ev6_63 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_ev6_64 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_ev6_65 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_ev6_66 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_ev6_67 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_ev6_68 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_ev6_69 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_ev6_70 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_ev6_71 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_ev6_72 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_ev6_73 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_ev6_74 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_ev6_75 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_ev6_76 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_ev6_77 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_ev6_78 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_ev6_79 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_ev6_80 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_ev6_81 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_ev6_82 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_ev6_83 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_ev6_84 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_ev6_85 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_ev6_86 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_ev6_87 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_ev6_88 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_ev6_89 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_ev6_90 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_ev6_91 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_ev6_92 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_ev6_93 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_ev6_94 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_ev6_95 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_ev6_96 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_ev6_97 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_ev6_98 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_ev6_99 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_ev6_100 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_ev6_101 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_ev6_102 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_ev6_103 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_ev6_104 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_ev6_105 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_ev6_106 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_ev6_107 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_ev6_108 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_ev6_109 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_ev6_110 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_ev6_111 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_ev6_112 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_ev6_113 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_ev6_114 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_ev6_115 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_ev6_116 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_ev6_117 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_ev6_118 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_ev6_119 <|
  hr
private theorem m9t07p_03bbba_ev6_ok_s2 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07p_03bbba_m11 m9t07p_03bbba_m12 m9t07p_03bbba_m22
      m9t07p_03bbba_m11Col m9t07p_03bbba_m12Col m9t07p_03bbba_m22Col
      m9t07p_03bbba_hsI m9t07p_03bbba_hσI m9t07p_03bbba_heI
      6 48 1
      1369 128 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07p_03bbba_m11 m9t07p_03bbba_m12 m9t07p_03bbba_m22
      m9t07p_03bbba_m11Col m9t07p_03bbba_m12Col m9t07p_03bbba_m22Col
      m9t07p_03bbba_hsI m9t07p_03bbba_hσI m9t07p_03bbba_heI
      6 48 1
      302 32 (m9t07p_03bbba_ev6_boxes_c2 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_ev6_120 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_ev6_121 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_ev6_122 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_ev6_123 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_ev6_124 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_ev6_125 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_ev6_126 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_ev6_127 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_ev6_128 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_ev6_129 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_ev6_130 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_ev6_131 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_ev6_132 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_ev6_133 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_ev6_134 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_ev6_135 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_ev6_136 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_ev6_137 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_ev6_138 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_ev6_139 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_ev6_140 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_ev6_141 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_ev6_142 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_ev6_143 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_ev6_144 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_ev6_145 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_ev6_146 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_ev6_147 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_ev6_148 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_ev6_149 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_ev6_150 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_ev6_151 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_ev6_152 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_ev6_153 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_ev6_154 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_ev6_155 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_ev6_156 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_ev6_157 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_ev6_158 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_ev6_159 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_ev6_160 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_ev6_161 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_ev6_162 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_ev6_163 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_ev6_164 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_ev6_165 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_ev6_166 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_ev6_167 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_ev6_168 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_ev6_169 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_ev6_170 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_ev6_171 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_ev6_172 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_ev6_173 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_ev6_174 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_ev6_175 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_ev6_176 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_ev6_177 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_ev6_178 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_ev6_179 <|
  hr
private theorem m9t07p_03bbba_ev6_ok_s3 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07p_03bbba_m11 m9t07p_03bbba_m12 m9t07p_03bbba_m22
      m9t07p_03bbba_m11Col m9t07p_03bbba_m12Col m9t07p_03bbba_m22Col
      m9t07p_03bbba_hsI m9t07p_03bbba_hσI m9t07p_03bbba_heI
      6 48 1
      735 64 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07p_03bbba_m11 m9t07p_03bbba_m12 m9t07p_03bbba_m22
      m9t07p_03bbba_m11Col m9t07p_03bbba_m12Col m9t07p_03bbba_m22Col
      m9t07p_03bbba_hsI m9t07p_03bbba_hσI m9t07p_03bbba_heI
      6 48 1
      1369 128 (m9t07p_03bbba_ev6_boxes_c3 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_ev6_180 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_ev6_181 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_ev6_182 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_ev6_183 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_ev6_184 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_ev6_185 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_ev6_186 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_ev6_187 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_ev6_188 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_ev6_189 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_ev6_190 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_ev6_191 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_ev6_192 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_ev6_193 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_ev6_194 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_ev6_195 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_ev6_196 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_ev6_197 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_ev6_198 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_ev6_199 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_ev6_200 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_ev6_201 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_ev6_202 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_ev6_203 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_ev6_204 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_ev6_205 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_ev6_206 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_ev6_207 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_ev6_208 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_ev6_209 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_ev6_210 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_ev6_211 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_ev6_212 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_ev6_213 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_ev6_214 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_ev6_215 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_ev6_216 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_ev6_217 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_ev6_218 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_ev6_219 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_ev6_220 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_ev6_221 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_ev6_222 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_ev6_223 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_ev6_224 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_ev6_225 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_ev6_226 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_ev6_227 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_ev6_228 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_ev6_229 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_ev6_230 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_ev6_231 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_ev6_232 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_ev6_233 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_ev6_234 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_ev6_235 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_ev6_236 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_ev6_237 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_ev6_238 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_ev6_239 <|
  hr
private theorem m9t07p_03bbba_ev6_ok_s4 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07p_03bbba_m11 m9t07p_03bbba_m12 m9t07p_03bbba_m22
      m9t07p_03bbba_m11Col m9t07p_03bbba_m12Col m9t07p_03bbba_m22Col
      m9t07p_03bbba_hsI m9t07p_03bbba_hσI m9t07p_03bbba_heI
      6 48 1
      1109 64 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07p_03bbba_m11 m9t07p_03bbba_m12 m9t07p_03bbba_m22
      m9t07p_03bbba_m11Col m9t07p_03bbba_m12Col m9t07p_03bbba_m22Col
      m9t07p_03bbba_hsI m9t07p_03bbba_hσI m9t07p_03bbba_heI
      6 48 1
      735 64 (m9t07p_03bbba_ev6_boxes_c4 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_ev6_240 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_ev6_241 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_ev6_242 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_ev6_243 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_ev6_244 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_ev6_245 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_ev6_246 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_ev6_247 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_ev6_248 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_ev6_249 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_ev6_250 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_ev6_251 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_ev6_252 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_ev6_253 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_ev6_254 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_ev6_255 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_ev6_256 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_ev6_257 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_ev6_258 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_ev6_259 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_ev6_260 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_ev6_261 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_ev6_262 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_ev6_263 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_ev6_264 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_ev6_265 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_ev6_266 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_ev6_267 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_ev6_268 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_ev6_269 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_ev6_270 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_ev6_271 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_ev6_272 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_ev6_273 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_ev6_274 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_ev6_275 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_ev6_276 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_ev6_277 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_ev6_278 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_ev6_279 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_ev6_280 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_ev6_281 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_ev6_282 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_ev6_283 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_ev6_284 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_ev6_285 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_ev6_286 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_ev6_287 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_ev6_288 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_ev6_289 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_ev6_290 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_ev6_291 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_ev6_292 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_ev6_293 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_ev6_294 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_ev6_295 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_ev6_296 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_ev6_297 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_ev6_298 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_ev6_299 <|
  hr
private theorem m9t07p_03bbba_ev6_ok_last :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07p_03bbba_m11 m9t07p_03bbba_m12 m9t07p_03bbba_m22
      m9t07p_03bbba_m11Col m9t07p_03bbba_m12Col m9t07p_03bbba_m22Col
      m9t07p_03bbba_hsI m9t07p_03bbba_hσI m9t07p_03bbba_heI
      6 48 1
      1109 64 m9t07p_03bbba_ev6_boxes_c5 = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_ev6_300 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_ev6_301 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_ev6_302 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_ev6_303 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_ev6_304 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_ev6_305 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_ev6_306 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_ev6_307 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_ev6_308 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_ev6_309 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_ev6_310 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_ev6_311 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_ev6_312 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_ev6_313 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_ev6_314 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_ev6_315 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_ev6_316 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_ev6_317 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_ev6_318 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_ev6_319 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_ev6_320 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_ev6_321 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_ev6_322 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_ev6_323 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_ev6_324 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_ev6_325 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_ev6_326 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_ev6_327 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_ev6_328 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_ev6_329 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_ev6_330 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_ev6_331 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_ev6_332 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_ev6_333 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_ev6_334 <|
  checkEvenSpinBoxesFast_nil (by decide)
theorem m9t07p_03bbba_ev6_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07p_03bbba_m11 m9t07p_03bbba_m12 m9t07p_03bbba_m22
      m9t07p_03bbba_m11Col m9t07p_03bbba_m12Col m9t07p_03bbba_m22Col
      m9t07p_03bbba_hsI m9t07p_03bbba_hσI m9t07p_03bbba_heI
      6 48 1
      7 1 m9t07p_03bbba_ev6_boxes = true :=
  m9t07p_03bbba_ev6_ok_s0 <|
  m9t07p_03bbba_ev6_ok_s1 <|
  m9t07p_03bbba_ev6_ok_s2 <|
  m9t07p_03bbba_ev6_ok_s3 <|
  m9t07p_03bbba_ev6_ok_s4 <|
  m9t07p_03bbba_ev6_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
