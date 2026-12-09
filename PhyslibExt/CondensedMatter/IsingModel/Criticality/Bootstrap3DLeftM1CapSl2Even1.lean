/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM1CapSl2Core

/-!
# Mixed Even Continuum Chunk 1 for `[0.501828125, 0.501875] x [1.1205, 1.1355]` (`P46-C2b-7`)

Even spins `ℓ ∈ [2..2]` for `lm1CapSl2` (`Λ = 9`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem lm1CapSl2_ev2_0 :
    lm1CapSl2_evBoxOk 2 ⟨96, 97, 32, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl2_ev2_1 :
    lm1CapSl2_evBoxOk 2 ⟨97, 99, 32, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl2_ev2_2 :
    lm1CapSl2_evBoxOk 2 ⟨99, 101, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl2_ev2_3 :
    lm1CapSl2_evBoxOk 2 ⟨101, 103, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl2_ev2_4 :
    lm1CapSl2_evBoxOk 2 ⟨103, 105, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl2_ev2_5 :
    lm1CapSl2_evBoxOk 2 ⟨105, 107, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl2_ev2_6 :
    lm1CapSl2_evBoxOk 2 ⟨107, 109, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl2_ev2_7 :
    lm1CapSl2_evBoxOk 2 ⟨109, 111, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl2_ev2_8 :
    lm1CapSl2_evBoxOk 2 ⟨111, 113, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl2_ev2_9 :
    lm1CapSl2_evBoxOk 2 ⟨113, 115, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl2_ev2_10 :
    lm1CapSl2_evBoxOk 2 ⟨115, 117, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl2_ev2_11 :
    lm1CapSl2_evBoxOk 2 ⟨117, 119, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl2_ev2_12 :
    lm1CapSl2_evBoxOk 2 ⟨119, 121, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl2_ev2_13 :
    lm1CapSl2_evBoxOk 2 ⟨121, 123, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl2_ev2_14 :
    lm1CapSl2_evBoxOk 2 ⟨123, 125, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl2_ev2_15 :
    lm1CapSl2_evBoxOk 2 ⟨125, 127, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl2_ev2_16 :
    lm1CapSl2_evBoxOk 2 ⟨127, 129, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl2_ev2_17 :
    lm1CapSl2_evBoxOk 2 ⟨129, 131, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl2_ev2_18 :
    lm1CapSl2_evBoxOk 2 ⟨131, 133, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl2_ev2_19 :
    lm1CapSl2_evBoxOk 2 ⟨133, 135, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl2_ev2_20 :
    lm1CapSl2_evBoxOk 2 ⟨135, 137, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl2_ev2_21 :
    lm1CapSl2_evBoxOk 2 ⟨137, 139, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl2_ev2_22 :
    lm1CapSl2_evBoxOk 2 ⟨139, 141, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl2_ev2_23 :
    lm1CapSl2_evBoxOk 2 ⟨141, 143, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl2_ev2_24 :
    lm1CapSl2_evBoxOk 2 ⟨143, 145, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl2_ev2_25 :
    lm1CapSl2_evBoxOk 2 ⟨145, 147, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl2_ev2_26 :
    lm1CapSl2_evBoxOk 2 ⟨147, 149, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl2_ev2_27 :
    lm1CapSl2_evBoxOk 2 ⟨149, 151, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl2_ev2_28 :
    lm1CapSl2_evBoxOk 2 ⟨151, 153, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl2_ev2_29 :
    lm1CapSl2_evBoxOk 2 ⟨153, 155, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl2_ev2_30 :
    lm1CapSl2_evBoxOk 2 ⟨155, 157, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl2_ev2_31 :
    lm1CapSl2_evBoxOk 2 ⟨157, 159, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl2_ev2_32 :
    lm1CapSl2_evBoxOk 2 ⟨159, 161, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl2_ev2_33 :
    lm1CapSl2_evBoxOk 2 ⟨161, 163, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl2_ev2_34 :
    lm1CapSl2_evBoxOk 2 ⟨163, 165, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl2_ev2_35 :
    lm1CapSl2_evBoxOk 2 ⟨165, 167, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl2_ev2_36 :
    lm1CapSl2_evBoxOk 2 ⟨167, 169, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl2_ev2_37 :
    lm1CapSl2_evBoxOk 2 ⟨169, 171, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl2_ev2_38 :
    lm1CapSl2_evBoxOk 2 ⟨171, 173, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl2_ev2_39 :
    lm1CapSl2_evBoxOk 2 ⟨173, 175, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl2_ev2_40 :
    lm1CapSl2_evBoxOk 2 ⟨175, 177, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl2_ev2_41 :
    lm1CapSl2_evBoxOk 2 ⟨177, 179, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl2_ev2_42 :
    lm1CapSl2_evBoxOk 2 ⟨179, 181, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl2_ev2_43 :
    lm1CapSl2_evBoxOk 2 ⟨181, 183, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl2_ev2_44 :
    lm1CapSl2_evBoxOk 2 ⟨183, 185, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl2_ev2_45 :
    lm1CapSl2_evBoxOk 2 ⟨185, 187, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl2_ev2_46 :
    lm1CapSl2_evBoxOk 2 ⟨187, 189, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl2_ev2_47 :
    lm1CapSl2_evBoxOk 2 ⟨189, 191, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl2_ev2_48 :
    lm1CapSl2_evBoxOk 2 ⟨191, 193, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl2_ev2_49 :
    lm1CapSl2_evBoxOk 2 ⟨193, 195, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl2_ev2_50 :
    lm1CapSl2_evBoxOk 2 ⟨195, 197, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl2_ev2_51 :
    lm1CapSl2_evBoxOk 2 ⟨197, 199, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl2_ev2_52 :
    lm1CapSl2_evBoxOk 2 ⟨199, 201, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl2_ev2_53 :
    lm1CapSl2_evBoxOk 2 ⟨201, 203, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl2_ev2_54 :
    lm1CapSl2_evBoxOk 2 ⟨203, 205, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl2_ev2_55 :
    lm1CapSl2_evBoxOk 2 ⟨205, 207, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl2_ev2_56 :
    lm1CapSl2_evBoxOk 2 ⟨207, 209, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl2_ev2_57 :
    lm1CapSl2_evBoxOk 2 ⟨209, 211, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl2_ev2_58 :
    lm1CapSl2_evBoxOk 2 ⟨211, 213, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl2_ev2_59 :
    lm1CapSl2_evBoxOk 2 ⟨213, 215, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl2_ev2_60 :
    lm1CapSl2_evBoxOk 2 ⟨215, 217, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl2_ev2_61 :
    lm1CapSl2_evBoxOk 2 ⟨217, 219, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl2_ev2_62 :
    lm1CapSl2_evBoxOk 2 ⟨219, 221, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl2_ev2_63 :
    lm1CapSl2_evBoxOk 2 ⟨221, 223, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl2_ev2_64 :
    lm1CapSl2_evBoxOk 2 ⟨223, 225, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl2_ev2_65 :
    lm1CapSl2_evBoxOk 2 ⟨225, 227, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl2_ev2_66 :
    lm1CapSl2_evBoxOk 2 ⟨227, 229, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl2_ev2_67 :
    lm1CapSl2_evBoxOk 2 ⟨229, 231, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl2_ev2_68 :
    lm1CapSl2_evBoxOk 2 ⟨231, 233, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl2_ev2_69 :
    lm1CapSl2_evBoxOk 2 ⟨233, 235, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl2_ev2_70 :
    lm1CapSl2_evBoxOk 2 ⟨235, 237, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl2_ev2_71 :
    lm1CapSl2_evBoxOk 2 ⟨237, 239, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl2_ev2_72 :
    lm1CapSl2_evBoxOk 2 ⟨239, 241, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl2_ev2_73 :
    lm1CapSl2_evBoxOk 2 ⟨241, 243, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl2_ev2_74 :
    lm1CapSl2_evBoxOk 2 ⟨243, 245, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl2_ev2_75 :
    lm1CapSl2_evBoxOk 2 ⟨245, 247, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl2_ev2_76 :
    lm1CapSl2_evBoxOk 2 ⟨247, 249, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl2_ev2_77 :
    lm1CapSl2_evBoxOk 2 ⟨249, 251, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl2_ev2_78 :
    lm1CapSl2_evBoxOk 2 ⟨251, 253, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl2_ev2_79 :
    lm1CapSl2_evBoxOk 2 ⟨253, 255, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl2_ev2_80 :
    lm1CapSl2_evBoxOk 2 ⟨255, 257, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl2_ev2_81 :
    lm1CapSl2_evBoxOk 2 ⟨257, 259, 32, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl2_ev2_82 :
    lm1CapSl2_evBoxOk 2 ⟨259, 261, 32, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl2_ev2_83 :
    lm1CapSl2_evBoxOk 2 ⟨261, 263, 32, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl2_ev2_84 :
    lm1CapSl2_evBoxOk 2 ⟨263, 267, 32, 16, 5, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl2_ev2_85 :
    lm1CapSl2_evBoxOk 2 ⟨267, 271, 32, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl2_ev2_86 :
    lm1CapSl2_evBoxOk 2 ⟨271, 275, 32, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl2_ev2_87 :
    lm1CapSl2_evBoxOk 2 ⟨275, 279, 32, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl2_ev2_88 :
    lm1CapSl2_evBoxOk 2 ⟨279, 283, 32, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl2_ev2_89 :
    lm1CapSl2_evBoxOk 2 ⟨283, 287, 32, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl2_ev2_90 :
    lm1CapSl2_evBoxOk 2 ⟨287, 291, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl2_ev2_91 :
    lm1CapSl2_evBoxOk 2 ⟨291, 295, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl2_ev2_92 :
    lm1CapSl2_evBoxOk 2 ⟨295, 299, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl2_ev2_93 :
    lm1CapSl2_evBoxOk 2 ⟨299, 303, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl2_ev2_94 :
    lm1CapSl2_evBoxOk 2 ⟨303, 307, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl2_ev2_95 :
    lm1CapSl2_evBoxOk 2 ⟨307, 311, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl2_ev2_96 :
    lm1CapSl2_evBoxOk 2 ⟨311, 315, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl2_ev2_97 :
    lm1CapSl2_evBoxOk 2 ⟨315, 323, 32, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl2_ev2_98 :
    lm1CapSl2_evBoxOk 2 ⟨323, 331, 32, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl2_ev2_99 :
    lm1CapSl2_evBoxOk 2 ⟨331, 339, 32, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl2_ev2_100 :
    lm1CapSl2_evBoxOk 2 ⟨339, 347, 32, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl2_ev2_101 :
    lm1CapSl2_evBoxOk 2 ⟨347, 355, 32, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl2_ev2_102 :
    lm1CapSl2_evBoxOk 2 ⟨355, 363, 32, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl2_ev2_103 :
    lm1CapSl2_evBoxOk 2 ⟨363, 371, 32, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl2_ev2_104 :
    lm1CapSl2_evBoxOk 2 ⟨371, 379, 32, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl2_ev2_105 :
    lm1CapSl2_evBoxOk 2 ⟨379, 387, 32, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl2_ev2_106 :
    lm1CapSl2_evBoxOk 2 ⟨387, 395, 32, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl2_ev2_107 :
    lm1CapSl2_evBoxOk 2 ⟨395, 403, 32, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl2_ev2_108 :
    lm1CapSl2_evBoxOk 2 ⟨403, 411, 32, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl2_ev2_109 :
    lm1CapSl2_evBoxOk 2 ⟨411, 419, 32, 14, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl2_ev2_110 :
    lm1CapSl2_evBoxOk 2 ⟨419, 435, 32, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl2_ev2_111 :
    lm1CapSl2_evBoxOk 2 ⟨435, 451, 32, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl2_ev2_112 :
    lm1CapSl2_evBoxOk 2 ⟨451, 467, 32, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl2_ev2_113 :
    lm1CapSl2_evBoxOk 2 ⟨467, 483, 32, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl2_ev2_114 :
    lm1CapSl2_evBoxOk 2 ⟨483, 499, 32, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl2_ev2_115 :
    lm1CapSl2_evBoxOk 2 ⟨499, 515, 32, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl2_ev2_116 :
    lm1CapSl2_evBoxOk 2 ⟨515, 531, 32, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl2_ev2_117 :
    lm1CapSl2_evBoxOk 2 ⟨531, 547, 32, 12, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl2_ev2_118 :
    lm1CapSl2_evBoxOk 2 ⟨547, 563, 32, 12, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl2_ev2_119 :
    lm1CapSl2_evBoxOk 2 ⟨563, 579, 32, 12, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl2_ev2_120 :
    lm1CapSl2_evBoxOk 2 ⟨579, 595, 32, 11, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl2_ev2_121 :
    lm1CapSl2_evBoxOk 2 ⟨595, 611, 32, 11, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl2_ev2_122 :
    lm1CapSl2_evBoxOk 2 ⟨611, 627, 32, 11, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl2_ev2_123 :
    lm1CapSl2_evBoxOk 2 ⟨627, 643, 32, 11, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl2_ev2_124 :
    lm1CapSl2_evBoxOk 2 ⟨643, 675, 32, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl2_ev2_125 :
    lm1CapSl2_evBoxOk 2 ⟨675, 707, 32, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl2_ev2_126 :
    lm1CapSl2_evBoxOk 2 ⟨707, 739, 32, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl2_ev2_127 :
    lm1CapSl2_evBoxOk 2 ⟨739, 771, 32, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl2_ev2_128 :
    lm1CapSl2_evBoxOk 2 ⟨771, 803, 32, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1CapSl2_ev2_129 :
    lm1CapSl2_evBoxOk 2 ⟨803, 835, 32, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1CapSl2_ev2_130 :
    lm1CapSl2_evBoxOk 2 ⟨835, 867, 32, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1CapSl2_ev2_131 :
    lm1CapSl2_evBoxOk 2 ⟨867, 899, 32, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1CapSl2_ev2_132 :
    lm1CapSl2_evBoxOk 2 ⟨899, 931, 32, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1CapSl2_ev2_133 :
    lm1CapSl2_evBoxOk 2 ⟨931, 963, 32, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem lm1CapSl2_ev2_134 :
    lm1CapSl2_evBoxOk 2 ⟨963, 995, 32, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem lm1CapSl2_ev2_135 :
    lm1CapSl2_evBoxOk 2 ⟨995, 1027, 32, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem lm1CapSl2_ev2_136 :
    lm1CapSl2_evBoxOk 2 ⟨1027, 1059, 32, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem lm1CapSl2_ev2_137 :
    lm1CapSl2_evBoxOk 2 ⟨1059, 1091, 32, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem lm1CapSl2_ev2_138 :
    lm1CapSl2_evBoxOk 2 ⟨1091, 1155, 32, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl2_ev2_139 :
    lm1CapSl2_evBoxOk 2 ⟨2310, 2435, 64, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm1CapSl2_ev2_140 :
    lm1CapSl2_evBoxOk 2 ⟨2435, 2560, 64, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem lm1CapSl2_ev2_ok_s0 {rest : List EvenFastBox}
    (hr :
      checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm1CapSl2_m11 lm1CapSl2_m12 lm1CapSl2_m22
      lm1CapSl2_m11Col lm1CapSl2_m12Col lm1CapSl2_m22Col
      lm1CapSl2_hsI lm1CapSl2_hσI lm1CapSl2_heI
      2 40 1
      215 32 rest = true) :
    checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm1CapSl2_m11 lm1CapSl2_m12 lm1CapSl2_m22
      lm1CapSl2_m11Col lm1CapSl2_m12Col lm1CapSl2_m22Col
      lm1CapSl2_hsI lm1CapSl2_hσI lm1CapSl2_heI
      2 40 1
      3 1 (lm1CapSl2_ev2_boxes_c0 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl2_ev2_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl2_ev2_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl2_ev2_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl2_ev2_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl2_ev2_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl2_ev2_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl2_ev2_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl2_ev2_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl2_ev2_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl2_ev2_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl2_ev2_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl2_ev2_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl2_ev2_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl2_ev2_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl2_ev2_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl2_ev2_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl2_ev2_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl2_ev2_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl2_ev2_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl2_ev2_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl2_ev2_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl2_ev2_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl2_ev2_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl2_ev2_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl2_ev2_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl2_ev2_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl2_ev2_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl2_ev2_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl2_ev2_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl2_ev2_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl2_ev2_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl2_ev2_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl2_ev2_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl2_ev2_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl2_ev2_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl2_ev2_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl2_ev2_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl2_ev2_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl2_ev2_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl2_ev2_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl2_ev2_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl2_ev2_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl2_ev2_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl2_ev2_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl2_ev2_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl2_ev2_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl2_ev2_46 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl2_ev2_47 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl2_ev2_48 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl2_ev2_49 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl2_ev2_50 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl2_ev2_51 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl2_ev2_52 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl2_ev2_53 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl2_ev2_54 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl2_ev2_55 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl2_ev2_56 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl2_ev2_57 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl2_ev2_58 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl2_ev2_59 <|
  hr
private theorem lm1CapSl2_ev2_ok_s1 {rest : List EvenFastBox}
    (hr :
      checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm1CapSl2_m11 lm1CapSl2_m12 lm1CapSl2_m22
      lm1CapSl2_m11Col lm1CapSl2_m12Col lm1CapSl2_m22Col
      lm1CapSl2_hsI lm1CapSl2_hσI lm1CapSl2_heI
      2 40 1
      579 32 rest = true) :
    checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm1CapSl2_m11 lm1CapSl2_m12 lm1CapSl2_m22
      lm1CapSl2_m11Col lm1CapSl2_m12Col lm1CapSl2_m22Col
      lm1CapSl2_hsI lm1CapSl2_hσI lm1CapSl2_heI
      2 40 1
      215 32 (lm1CapSl2_ev2_boxes_c1 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl2_ev2_60 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl2_ev2_61 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl2_ev2_62 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl2_ev2_63 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl2_ev2_64 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl2_ev2_65 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl2_ev2_66 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl2_ev2_67 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl2_ev2_68 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl2_ev2_69 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl2_ev2_70 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl2_ev2_71 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl2_ev2_72 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl2_ev2_73 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl2_ev2_74 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl2_ev2_75 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl2_ev2_76 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl2_ev2_77 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl2_ev2_78 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl2_ev2_79 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl2_ev2_80 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl2_ev2_81 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl2_ev2_82 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl2_ev2_83 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl2_ev2_84 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl2_ev2_85 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl2_ev2_86 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl2_ev2_87 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl2_ev2_88 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl2_ev2_89 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl2_ev2_90 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl2_ev2_91 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl2_ev2_92 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl2_ev2_93 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl2_ev2_94 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl2_ev2_95 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl2_ev2_96 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl2_ev2_97 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl2_ev2_98 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl2_ev2_99 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl2_ev2_100 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl2_ev2_101 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl2_ev2_102 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl2_ev2_103 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl2_ev2_104 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl2_ev2_105 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl2_ev2_106 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl2_ev2_107 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl2_ev2_108 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl2_ev2_109 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl2_ev2_110 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl2_ev2_111 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl2_ev2_112 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl2_ev2_113 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl2_ev2_114 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl2_ev2_115 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl2_ev2_116 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl2_ev2_117 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl2_ev2_118 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl2_ev2_119 <|
  hr
private theorem lm1CapSl2_ev2_ok_last :
    checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm1CapSl2_m11 lm1CapSl2_m12 lm1CapSl2_m22
      lm1CapSl2_m11Col lm1CapSl2_m12Col lm1CapSl2_m22Col
      lm1CapSl2_hsI lm1CapSl2_hσI lm1CapSl2_heI
      2 40 1
      579 32 lm1CapSl2_ev2_boxes_c2 = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl2_ev2_120 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl2_ev2_121 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl2_ev2_122 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl2_ev2_123 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl2_ev2_124 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl2_ev2_125 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl2_ev2_126 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl2_ev2_127 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl2_ev2_128 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl2_ev2_129 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl2_ev2_130 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl2_ev2_131 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl2_ev2_132 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl2_ev2_133 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl2_ev2_134 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl2_ev2_135 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl2_ev2_136 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl2_ev2_137 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl2_ev2_138 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl2_ev2_139 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl2_ev2_140 <|
  checkEvenSpinBoxesFast_nil (by decide)
theorem lm1CapSl2_ev2_ok :
    checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm1CapSl2_m11 lm1CapSl2_m12 lm1CapSl2_m22
      lm1CapSl2_m11Col lm1CapSl2_m12Col lm1CapSl2_m22Col
      lm1CapSl2_hsI lm1CapSl2_hσI lm1CapSl2_heI
      2 40 1
      3 1 lm1CapSl2_ev2_boxes = true :=
  lm1CapSl2_ev2_ok_s0 <|
  lm1CapSl2_ev2_ok_s1 <|
  lm1CapSl2_ev2_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
