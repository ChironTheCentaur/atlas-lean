/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM1CapSl3aCore

/-!
# Mixed Even Continuum Chunk 1 for `[0.501828125, 0.501875] x [1.1355, 1.1450]` (`P46-C2b-7`)

Even spins `ℓ ∈ [2..2]` for `lm1CapSl3a` (`Λ = 9`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem lm1CapSl3a_ev2_0 :
    lm1CapSl3a_evBoxOk 2 ⟨96, 97, 32, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_ev2_1 :
    lm1CapSl3a_evBoxOk 2 ⟨97, 98, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_ev2_2 :
    lm1CapSl3a_evBoxOk 2 ⟨49, 50, 16, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_ev2_3 :
    lm1CapSl3a_evBoxOk 2 ⟨50, 51, 16, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_ev2_4 :
    lm1CapSl3a_evBoxOk 2 ⟨51, 52, 16, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_ev2_5 :
    lm1CapSl3a_evBoxOk 2 ⟨52, 53, 16, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_ev2_6 :
    lm1CapSl3a_evBoxOk 2 ⟨53, 54, 16, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_ev2_7 :
    lm1CapSl3a_evBoxOk 2 ⟨54, 55, 16, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_ev2_8 :
    lm1CapSl3a_evBoxOk 2 ⟨55, 56, 16, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_ev2_9 :
    lm1CapSl3a_evBoxOk 2 ⟨56, 57, 16, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_ev2_10 :
    lm1CapSl3a_evBoxOk 2 ⟨57, 58, 16, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_ev2_11 :
    lm1CapSl3a_evBoxOk 2 ⟨58, 59, 16, 19, 7, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_ev2_12 :
    lm1CapSl3a_evBoxOk 2 ⟨59, 60, 16, 19, 7, 2⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_ev2_13 :
    lm1CapSl3a_evBoxOk 2 ⟨120, 121, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_ev2_14 :
    lm1CapSl3a_evBoxOk 2 ⟨121, 122, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_ev2_15 :
    lm1CapSl3a_evBoxOk 2 ⟨122, 123, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_ev2_16 :
    lm1CapSl3a_evBoxOk 2 ⟨123, 124, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_ev2_17 :
    lm1CapSl3a_evBoxOk 2 ⟨124, 125, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_ev2_18 :
    lm1CapSl3a_evBoxOk 2 ⟨125, 126, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_ev2_19 :
    lm1CapSl3a_evBoxOk 2 ⟨126, 127, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_ev2_20 :
    lm1CapSl3a_evBoxOk 2 ⟨127, 128, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_ev2_21 :
    lm1CapSl3a_evBoxOk 2 ⟨128, 129, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_ev2_22 :
    lm1CapSl3a_evBoxOk 2 ⟨129, 130, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_ev2_23 :
    lm1CapSl3a_evBoxOk 2 ⟨130, 131, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_ev2_24 :
    lm1CapSl3a_evBoxOk 2 ⟨131, 132, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_ev2_25 :
    lm1CapSl3a_evBoxOk 2 ⟨132, 133, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_ev2_26 :
    lm1CapSl3a_evBoxOk 2 ⟨133, 134, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_ev2_27 :
    lm1CapSl3a_evBoxOk 2 ⟨134, 135, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_ev2_28 :
    lm1CapSl3a_evBoxOk 2 ⟨135, 136, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_ev2_29 :
    lm1CapSl3a_evBoxOk 2 ⟨136, 137, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_ev2_30 :
    lm1CapSl3a_evBoxOk 2 ⟨137, 138, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_ev2_31 :
    lm1CapSl3a_evBoxOk 2 ⟨138, 139, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_ev2_32 :
    lm1CapSl3a_evBoxOk 2 ⟨139, 140, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_ev2_33 :
    lm1CapSl3a_evBoxOk 2 ⟨140, 141, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_ev2_34 :
    lm1CapSl3a_evBoxOk 2 ⟨141, 142, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_ev2_35 :
    lm1CapSl3a_evBoxOk 2 ⟨142, 143, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_ev2_36 :
    lm1CapSl3a_evBoxOk 2 ⟨143, 144, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_ev2_37 :
    lm1CapSl3a_evBoxOk 2 ⟨144, 145, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_ev2_38 :
    lm1CapSl3a_evBoxOk 2 ⟨145, 146, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_ev2_39 :
    lm1CapSl3a_evBoxOk 2 ⟨146, 147, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_ev2_40 :
    lm1CapSl3a_evBoxOk 2 ⟨147, 149, 32, 18, 7, 2⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_ev2_41 :
    lm1CapSl3a_evBoxOk 2 ⟨149, 151, 32, 18, 6, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_ev2_42 :
    lm1CapSl3a_evBoxOk 2 ⟨151, 153, 32, 18, 6, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_ev2_43 :
    lm1CapSl3a_evBoxOk 2 ⟨153, 155, 32, 18, 6, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_ev2_44 :
    lm1CapSl3a_evBoxOk 2 ⟨155, 157, 32, 18, 6, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_ev2_45 :
    lm1CapSl3a_evBoxOk 2 ⟨157, 159, 32, 18, 6, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_ev2_46 :
    lm1CapSl3a_evBoxOk 2 ⟨159, 161, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_ev2_47 :
    lm1CapSl3a_evBoxOk 2 ⟨161, 163, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_ev2_48 :
    lm1CapSl3a_evBoxOk 2 ⟨163, 165, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_ev2_49 :
    lm1CapSl3a_evBoxOk 2 ⟨165, 167, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_ev2_50 :
    lm1CapSl3a_evBoxOk 2 ⟨167, 169, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_ev2_51 :
    lm1CapSl3a_evBoxOk 2 ⟨169, 171, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_ev2_52 :
    lm1CapSl3a_evBoxOk 2 ⟨171, 173, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_ev2_53 :
    lm1CapSl3a_evBoxOk 2 ⟨173, 175, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_ev2_54 :
    lm1CapSl3a_evBoxOk 2 ⟨175, 177, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_ev2_55 :
    lm1CapSl3a_evBoxOk 2 ⟨177, 179, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_ev2_56 :
    lm1CapSl3a_evBoxOk 2 ⟨179, 181, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_ev2_57 :
    lm1CapSl3a_evBoxOk 2 ⟨181, 183, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_ev2_58 :
    lm1CapSl3a_evBoxOk 2 ⟨183, 185, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_ev2_59 :
    lm1CapSl3a_evBoxOk 2 ⟨185, 187, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_ev2_60 :
    lm1CapSl3a_evBoxOk 2 ⟨187, 189, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_ev2_61 :
    lm1CapSl3a_evBoxOk 2 ⟨189, 191, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_ev2_62 :
    lm1CapSl3a_evBoxOk 2 ⟨191, 193, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_ev2_63 :
    lm1CapSl3a_evBoxOk 2 ⟨193, 195, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_ev2_64 :
    lm1CapSl3a_evBoxOk 2 ⟨195, 197, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_ev2_65 :
    lm1CapSl3a_evBoxOk 2 ⟨197, 199, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_ev2_66 :
    lm1CapSl3a_evBoxOk 2 ⟨199, 201, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_ev2_67 :
    lm1CapSl3a_evBoxOk 2 ⟨201, 203, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_ev2_68 :
    lm1CapSl3a_evBoxOk 2 ⟨203, 205, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_ev2_69 :
    lm1CapSl3a_evBoxOk 2 ⟨205, 207, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_ev2_70 :
    lm1CapSl3a_evBoxOk 2 ⟨207, 209, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_ev2_71 :
    lm1CapSl3a_evBoxOk 2 ⟨209, 211, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_ev2_72 :
    lm1CapSl3a_evBoxOk 2 ⟨211, 213, 32, 17, 6, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_ev2_73 :
    lm1CapSl3a_evBoxOk 2 ⟨213, 215, 32, 17, 6, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_ev2_74 :
    lm1CapSl3a_evBoxOk 2 ⟨215, 216, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_ev2_75 :
    lm1CapSl3a_evBoxOk 2 ⟨216, 217, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_ev2_76 :
    lm1CapSl3a_evBoxOk 2 ⟨217, 218, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_ev2_77 :
    lm1CapSl3a_evBoxOk 2 ⟨218, 219, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_ev2_78 :
    lm1CapSl3a_evBoxOk 2 ⟨219, 220, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_ev2_79 :
    lm1CapSl3a_evBoxOk 2 ⟨220, 221, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_ev2_80 :
    lm1CapSl3a_evBoxOk 2 ⟨221, 222, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_ev2_81 :
    lm1CapSl3a_evBoxOk 2 ⟨222, 223, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_ev2_82 :
    lm1CapSl3a_evBoxOk 2 ⟨223, 224, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_ev2_83 :
    lm1CapSl3a_evBoxOk 2 ⟨224, 225, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_ev2_84 :
    lm1CapSl3a_evBoxOk 2 ⟨225, 226, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_ev2_85 :
    lm1CapSl3a_evBoxOk 2 ⟨226, 227, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_ev2_86 :
    lm1CapSl3a_evBoxOk 2 ⟨227, 228, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_ev2_87 :
    lm1CapSl3a_evBoxOk 2 ⟨228, 229, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_ev2_88 :
    lm1CapSl3a_evBoxOk 2 ⟨229, 230, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_ev2_89 :
    lm1CapSl3a_evBoxOk 2 ⟨230, 231, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_ev2_90 :
    lm1CapSl3a_evBoxOk 2 ⟨231, 232, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_ev2_91 :
    lm1CapSl3a_evBoxOk 2 ⟨232, 233, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_ev2_92 :
    lm1CapSl3a_evBoxOk 2 ⟨233, 234, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_ev2_93 :
    lm1CapSl3a_evBoxOk 2 ⟨234, 235, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_ev2_94 :
    lm1CapSl3a_evBoxOk 2 ⟨235, 236, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_ev2_95 :
    lm1CapSl3a_evBoxOk 2 ⟨236, 237, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_ev2_96 :
    lm1CapSl3a_evBoxOk 2 ⟨237, 238, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_ev2_97 :
    lm1CapSl3a_evBoxOk 2 ⟨238, 239, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_ev2_98 :
    lm1CapSl3a_evBoxOk 2 ⟨239, 241, 32, 17, 6, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_ev2_99 :
    lm1CapSl3a_evBoxOk 2 ⟨241, 243, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_ev2_100 :
    lm1CapSl3a_evBoxOk 2 ⟨243, 245, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_ev2_101 :
    lm1CapSl3a_evBoxOk 2 ⟨245, 247, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_ev2_102 :
    lm1CapSl3a_evBoxOk 2 ⟨247, 249, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_ev2_103 :
    lm1CapSl3a_evBoxOk 2 ⟨249, 251, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_ev2_104 :
    lm1CapSl3a_evBoxOk 2 ⟨251, 253, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_ev2_105 :
    lm1CapSl3a_evBoxOk 2 ⟨253, 255, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_ev2_106 :
    lm1CapSl3a_evBoxOk 2 ⟨255, 257, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_ev2_107 :
    lm1CapSl3a_evBoxOk 2 ⟨257, 259, 32, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_ev2_108 :
    lm1CapSl3a_evBoxOk 2 ⟨259, 261, 32, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_ev2_109 :
    lm1CapSl3a_evBoxOk 2 ⟨261, 263, 32, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_ev2_110 :
    lm1CapSl3a_evBoxOk 2 ⟨263, 265, 32, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_ev2_111 :
    lm1CapSl3a_evBoxOk 2 ⟨265, 269, 32, 16, 5, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_ev2_112 :
    lm1CapSl3a_evBoxOk 2 ⟨269, 273, 32, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_ev2_113 :
    lm1CapSl3a_evBoxOk 2 ⟨273, 277, 32, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_ev2_114 :
    lm1CapSl3a_evBoxOk 2 ⟨277, 281, 32, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_ev2_115 :
    lm1CapSl3a_evBoxOk 2 ⟨281, 285, 32, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_ev2_116 :
    lm1CapSl3a_evBoxOk 2 ⟨285, 289, 32, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_ev2_117 :
    lm1CapSl3a_evBoxOk 2 ⟨289, 293, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_ev2_118 :
    lm1CapSl3a_evBoxOk 2 ⟨293, 297, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_ev2_119 :
    lm1CapSl3a_evBoxOk 2 ⟨297, 301, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_ev2_120 :
    lm1CapSl3a_evBoxOk 2 ⟨301, 305, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_ev2_121 :
    lm1CapSl3a_evBoxOk 2 ⟨305, 309, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_ev2_122 :
    lm1CapSl3a_evBoxOk 2 ⟨309, 313, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_ev2_123 :
    lm1CapSl3a_evBoxOk 2 ⟨313, 321, 32, 16, 6, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_ev2_124 :
    lm1CapSl3a_evBoxOk 2 ⟨321, 329, 32, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_ev2_125 :
    lm1CapSl3a_evBoxOk 2 ⟨329, 337, 32, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_ev2_126 :
    lm1CapSl3a_evBoxOk 2 ⟨337, 345, 32, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_ev2_127 :
    lm1CapSl3a_evBoxOk 2 ⟨345, 353, 32, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_ev2_128 :
    lm1CapSl3a_evBoxOk 2 ⟨353, 361, 32, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_ev2_129 :
    lm1CapSl3a_evBoxOk 2 ⟨361, 369, 32, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_ev2_130 :
    lm1CapSl3a_evBoxOk 2 ⟨369, 377, 32, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_ev2_131 :
    lm1CapSl3a_evBoxOk 2 ⟨377, 385, 32, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_ev2_132 :
    lm1CapSl3a_evBoxOk 2 ⟨385, 393, 32, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_ev2_133 :
    lm1CapSl3a_evBoxOk 2 ⟨393, 401, 32, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_ev2_134 :
    lm1CapSl3a_evBoxOk 2 ⟨401, 409, 32, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_ev2_135 :
    lm1CapSl3a_evBoxOk 2 ⟨409, 417, 32, 14, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_ev2_136 :
    lm1CapSl3a_evBoxOk 2 ⟨417, 433, 32, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_ev2_137 :
    lm1CapSl3a_evBoxOk 2 ⟨433, 449, 32, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_ev2_138 :
    lm1CapSl3a_evBoxOk 2 ⟨449, 465, 32, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_ev2_139 :
    lm1CapSl3a_evBoxOk 2 ⟨465, 481, 32, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_ev2_140 :
    lm1CapSl3a_evBoxOk 2 ⟨481, 497, 32, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_ev2_141 :
    lm1CapSl3a_evBoxOk 2 ⟨497, 513, 32, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_ev2_142 :
    lm1CapSl3a_evBoxOk 2 ⟨513, 529, 32, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_ev2_143 :
    lm1CapSl3a_evBoxOk 2 ⟨529, 545, 32, 12, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_ev2_144 :
    lm1CapSl3a_evBoxOk 2 ⟨545, 561, 32, 12, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_ev2_145 :
    lm1CapSl3a_evBoxOk 2 ⟨561, 577, 32, 12, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_ev2_146 :
    lm1CapSl3a_evBoxOk 2 ⟨577, 593, 32, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_ev2_147 :
    lm1CapSl3a_evBoxOk 2 ⟨593, 609, 32, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_ev2_148 :
    lm1CapSl3a_evBoxOk 2 ⟨609, 625, 32, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_ev2_149 :
    lm1CapSl3a_evBoxOk 2 ⟨625, 641, 32, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_ev2_150 :
    lm1CapSl3a_evBoxOk 2 ⟨641, 673, 32, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_ev2_151 :
    lm1CapSl3a_evBoxOk 2 ⟨673, 705, 32, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_ev2_152 :
    lm1CapSl3a_evBoxOk 2 ⟨705, 737, 32, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_ev2_153 :
    lm1CapSl3a_evBoxOk 2 ⟨737, 769, 32, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_ev2_154 :
    lm1CapSl3a_evBoxOk 2 ⟨769, 801, 32, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_ev2_155 :
    lm1CapSl3a_evBoxOk 2 ⟨801, 833, 32, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_ev2_156 :
    lm1CapSl3a_evBoxOk 2 ⟨833, 865, 32, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_ev2_157 :
    lm1CapSl3a_evBoxOk 2 ⟨865, 897, 32, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_ev2_158 :
    lm1CapSl3a_evBoxOk 2 ⟨897, 929, 32, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_ev2_159 :
    lm1CapSl3a_evBoxOk 2 ⟨929, 961, 32, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_ev2_160 :
    lm1CapSl3a_evBoxOk 2 ⟨961, 993, 32, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_ev2_161 :
    lm1CapSl3a_evBoxOk 2 ⟨993, 1025, 32, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_ev2_162 :
    lm1CapSl3a_evBoxOk 2 ⟨1025, 1057, 32, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_ev2_163 :
    lm1CapSl3a_evBoxOk 2 ⟨1057, 1089, 32, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_ev2_164 :
    lm1CapSl3a_evBoxOk 2 ⟨1089, 1153, 32, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_ev2_165 :
    lm1CapSl3a_evBoxOk 2 ⟨2306, 2433, 64, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_ev2_166 :
    lm1CapSl3a_evBoxOk 2 ⟨2433, 2560, 64, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_ev2_ok_s0 {rest : List EvenFastBox}
    (hr :
      checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm1CapSl3a_m11 lm1CapSl3a_m12 lm1CapSl3a_m22
      lm1CapSl3a_m11Col lm1CapSl3a_m12Col lm1CapSl3a_m22Col
      lm1CapSl3a_hsI lm1CapSl3a_hσI lm1CapSl3a_heI
      2 40 1
      187 32 rest = true) :
    checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm1CapSl3a_m11 lm1CapSl3a_m12 lm1CapSl3a_m22
      lm1CapSl3a_m11Col lm1CapSl3a_m12Col lm1CapSl3a_m22Col
      lm1CapSl3a_hsI lm1CapSl3a_hσI lm1CapSl3a_heI
      2 40 1
      3 1 (lm1CapSl3a_ev2_boxes_c0 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_ev2_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_ev2_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_ev2_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_ev2_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_ev2_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_ev2_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_ev2_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_ev2_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_ev2_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_ev2_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_ev2_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_ev2_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_ev2_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_ev2_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_ev2_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_ev2_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_ev2_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_ev2_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_ev2_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_ev2_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_ev2_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_ev2_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_ev2_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_ev2_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_ev2_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_ev2_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_ev2_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_ev2_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_ev2_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_ev2_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_ev2_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_ev2_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_ev2_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_ev2_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_ev2_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_ev2_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_ev2_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_ev2_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_ev2_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_ev2_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_ev2_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_ev2_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_ev2_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_ev2_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_ev2_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_ev2_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_ev2_46 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_ev2_47 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_ev2_48 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_ev2_49 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_ev2_50 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_ev2_51 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_ev2_52 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_ev2_53 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_ev2_54 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_ev2_55 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_ev2_56 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_ev2_57 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_ev2_58 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_ev2_59 <|
  hr
private theorem lm1CapSl3a_ev2_ok_s1 {rest : List EvenFastBox}
    (hr :
      checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm1CapSl3a_m11 lm1CapSl3a_m12 lm1CapSl3a_m22
      lm1CapSl3a_m11Col lm1CapSl3a_m12Col lm1CapSl3a_m22Col
      lm1CapSl3a_hsI lm1CapSl3a_hσI lm1CapSl3a_heI
      2 40 1
      301 32 rest = true) :
    checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm1CapSl3a_m11 lm1CapSl3a_m12 lm1CapSl3a_m22
      lm1CapSl3a_m11Col lm1CapSl3a_m12Col lm1CapSl3a_m22Col
      lm1CapSl3a_hsI lm1CapSl3a_hσI lm1CapSl3a_heI
      2 40 1
      187 32 (lm1CapSl3a_ev2_boxes_c1 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_ev2_60 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_ev2_61 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_ev2_62 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_ev2_63 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_ev2_64 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_ev2_65 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_ev2_66 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_ev2_67 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_ev2_68 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_ev2_69 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_ev2_70 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_ev2_71 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_ev2_72 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_ev2_73 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_ev2_74 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_ev2_75 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_ev2_76 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_ev2_77 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_ev2_78 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_ev2_79 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_ev2_80 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_ev2_81 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_ev2_82 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_ev2_83 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_ev2_84 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_ev2_85 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_ev2_86 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_ev2_87 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_ev2_88 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_ev2_89 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_ev2_90 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_ev2_91 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_ev2_92 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_ev2_93 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_ev2_94 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_ev2_95 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_ev2_96 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_ev2_97 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_ev2_98 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_ev2_99 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_ev2_100 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_ev2_101 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_ev2_102 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_ev2_103 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_ev2_104 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_ev2_105 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_ev2_106 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_ev2_107 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_ev2_108 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_ev2_109 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_ev2_110 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_ev2_111 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_ev2_112 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_ev2_113 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_ev2_114 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_ev2_115 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_ev2_116 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_ev2_117 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_ev2_118 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_ev2_119 <|
  hr
private theorem lm1CapSl3a_ev2_ok_last :
    checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm1CapSl3a_m11 lm1CapSl3a_m12 lm1CapSl3a_m22
      lm1CapSl3a_m11Col lm1CapSl3a_m12Col lm1CapSl3a_m22Col
      lm1CapSl3a_hsI lm1CapSl3a_hσI lm1CapSl3a_heI
      2 40 1
      301 32 lm1CapSl3a_ev2_boxes_c2 = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_ev2_120 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_ev2_121 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_ev2_122 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_ev2_123 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_ev2_124 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_ev2_125 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_ev2_126 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_ev2_127 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_ev2_128 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_ev2_129 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_ev2_130 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_ev2_131 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_ev2_132 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_ev2_133 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_ev2_134 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_ev2_135 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_ev2_136 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_ev2_137 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_ev2_138 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_ev2_139 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_ev2_140 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_ev2_141 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_ev2_142 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_ev2_143 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_ev2_144 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_ev2_145 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_ev2_146 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_ev2_147 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_ev2_148 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_ev2_149 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_ev2_150 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_ev2_151 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_ev2_152 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_ev2_153 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_ev2_154 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_ev2_155 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_ev2_156 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_ev2_157 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_ev2_158 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_ev2_159 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_ev2_160 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_ev2_161 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_ev2_162 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_ev2_163 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_ev2_164 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_ev2_165 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_ev2_166 <|
  checkEvenSpinBoxesFast_nil (by decide)
theorem lm1CapSl3a_ev2_ok :
    checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm1CapSl3a_m11 lm1CapSl3a_m12 lm1CapSl3a_m22
      lm1CapSl3a_m11Col lm1CapSl3a_m12Col lm1CapSl3a_m22Col
      lm1CapSl3a_hsI lm1CapSl3a_hσI lm1CapSl3a_heI
      2 40 1
      3 1 lm1CapSl3a_ev2_boxes = true :=
  lm1CapSl3a_ev2_ok_s0 <|
  lm1CapSl3a_ev2_ok_s1 <|
  lm1CapSl3a_ev2_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
