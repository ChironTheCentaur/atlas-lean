/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T1006Core

/-!
# Mixed Odd Chunk 4 for `[0.516,0.517]x[1.403,1.4035]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [4..4]` for `m9t10_06` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9t10_06_od4_0 :
    m9t10_06_odBoxOk 4
      ⟨40, 41, 8, 43, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9t10_06_od4_1 :
    m9t10_06_odBoxOk 4
      ⟨41, 42, 8, 43, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m9t10_06_od4_2 :
    m9t10_06_odBoxOk 4
      ⟨84, 85, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9t10_06_od4_3 :
    m9t10_06_odBoxOk 4
      ⟨85, 86, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9t10_06_od4_4 :
    m9t10_06_odBoxOk 4
      ⟨86, 87, 16, 43, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9t10_06_od4_5 :
    m9t10_06_odBoxOk 4
      ⟨87, 88, 16, 43, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9t10_06_od4_6 :
    m9t10_06_odBoxOk 4
      ⟨176, 177, 32, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_06_od4_7 :
    m9t10_06_odBoxOk 4
      ⟨177, 178, 32, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_06_od4_8 :
    m9t10_06_odBoxOk 4
      ⟨178, 179, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_06_od4_9 :
    m9t10_06_odBoxOk 4
      ⟨179, 180, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_06_od4_10 :
    m9t10_06_odBoxOk 4
      ⟨180, 181, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_06_od4_11 :
    m9t10_06_odBoxOk 4
      ⟨181, 182, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_06_od4_12 :
    m9t10_06_odBoxOk 4
      ⟨182, 183, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_06_od4_13 :
    m9t10_06_odBoxOk 4
      ⟨183, 184, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_06_od4_14 :
    m9t10_06_odBoxOk 4
      ⟨184, 185, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_06_od4_15 :
    m9t10_06_odBoxOk 4
      ⟨185, 186, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_06_od4_16 :
    m9t10_06_odBoxOk 4
      ⟨186, 187, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_06_od4_17 :
    m9t10_06_odBoxOk 4
      ⟨187, 188, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_06_od4_18 :
    m9t10_06_odBoxOk 4
      ⟨188, 189, 32, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_06_od4_19 :
    m9t10_06_odBoxOk 4
      ⟨378, 379, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_06_od4_20 :
    m9t10_06_odBoxOk 4
      ⟨379, 380, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_06_od4_21 :
    m9t10_06_odBoxOk 4
      ⟨380, 381, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_06_od4_22 :
    m9t10_06_odBoxOk 4
      ⟨381, 382, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_06_od4_23 :
    m9t10_06_odBoxOk 4
      ⟨382, 383, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_06_od4_24 :
    m9t10_06_odBoxOk 4
      ⟨383, 384, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_06_od4_25 :
    m9t10_06_odBoxOk 4
      ⟨384, 385, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_06_od4_26 :
    m9t10_06_odBoxOk 4
      ⟨385, 386, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_06_od4_27 :
    m9t10_06_odBoxOk 4
      ⟨386, 387, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_06_od4_28 :
    m9t10_06_odBoxOk 4
      ⟨387, 388, 64, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_06_od4_29 :
    m9t10_06_odBoxOk 4
      ⟨388, 389, 64, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_06_od4_30 :
    m9t10_06_odBoxOk 4
      ⟨389, 390, 64, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_06_od4_31 :
    m9t10_06_odBoxOk 4
      ⟨390, 391, 64, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_06_od4_32 :
    m9t10_06_odBoxOk 4
      ⟨391, 392, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_06_od4_33 :
    m9t10_06_odBoxOk 4
      ⟨392, 393, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_06_od4_34 :
    m9t10_06_odBoxOk 4
      ⟨393, 394, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_06_od4_35 :
    m9t10_06_odBoxOk 4
      ⟨394, 395, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_06_od4_36 :
    m9t10_06_odBoxOk 4
      ⟨395, 396, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_06_od4_37 :
    m9t10_06_odBoxOk 4
      ⟨396, 397, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_06_od4_38 :
    m9t10_06_odBoxOk 4
      ⟨397, 398, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_06_od4_39 :
    m9t10_06_odBoxOk 4
      ⟨398, 399, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_06_od4_40 :
    m9t10_06_odBoxOk 4
      ⟨399, 400, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_06_od4_41 :
    m9t10_06_odBoxOk 4
      ⟨200, 201, 32, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_06_od4_42 :
    m9t10_06_odBoxOk 4
      ⟨201, 202, 32, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_06_od4_43 :
    m9t10_06_odBoxOk 4
      ⟨202, 203, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_06_od4_44 :
    m9t10_06_odBoxOk 4
      ⟨203, 204, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_06_od4_45 :
    m9t10_06_odBoxOk 4
      ⟨204, 205, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_06_od4_46 :
    m9t10_06_odBoxOk 4
      ⟨205, 206, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_06_od4_47 :
    m9t10_06_odBoxOk 4
      ⟨206, 207, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_06_od4_48 :
    m9t10_06_odBoxOk 4
      ⟨207, 208, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_06_od4_49 :
    m9t10_06_odBoxOk 4
      ⟨208, 209, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_06_od4_50 :
    m9t10_06_odBoxOk 4
      ⟨209, 210, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_06_od4_51 :
    m9t10_06_odBoxOk 4
      ⟨210, 211, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_06_od4_52 :
    m9t10_06_odBoxOk 4
      ⟨211, 212, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_06_od4_53 :
    m9t10_06_odBoxOk 4
      ⟨212, 213, 32, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_06_od4_54 :
    m9t10_06_odBoxOk 4
      ⟨213, 214, 32, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_06_od4_55 :
    m9t10_06_odBoxOk 4
      ⟨214, 215, 32, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_06_od4_56 :
    m9t10_06_odBoxOk 4
      ⟨215, 216, 32, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_06_od4_57 :
    m9t10_06_odBoxOk 4
      ⟨216, 217, 32, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_06_od4_58 :
    m9t10_06_odBoxOk 4
      ⟨217, 218, 32, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_06_od4_59 :
    m9t10_06_odBoxOk 4
      ⟨218, 219, 32, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_06_od4_60 :
    m9t10_06_odBoxOk 4
      ⟨219, 220, 32, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_06_od4_61 :
    m9t10_06_odBoxOk 4
      ⟨220, 221, 32, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_06_od4_62 :
    m9t10_06_odBoxOk 4
      ⟨221, 223, 32, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_06_od4_63 :
    m9t10_06_odBoxOk 4
      ⟨223, 225, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_06_od4_64 :
    m9t10_06_odBoxOk 4
      ⟨225, 227, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_06_od4_65 :
    m9t10_06_odBoxOk 4
      ⟨227, 229, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_06_od4_66 :
    m9t10_06_odBoxOk 4
      ⟨229, 231, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_06_od4_67 :
    m9t10_06_odBoxOk 4
      ⟨231, 233, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_06_od4_68 :
    m9t10_06_odBoxOk 4
      ⟨233, 235, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_06_od4_69 :
    m9t10_06_odBoxOk 4
      ⟨235, 237, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_06_od4_70 :
    m9t10_06_odBoxOk 4
      ⟨237, 239, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_06_od4_71 :
    m9t10_06_odBoxOk 4
      ⟨239, 241, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_06_od4_72 :
    m9t10_06_odBoxOk 4
      ⟨241, 243, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_06_od4_73 :
    m9t10_06_odBoxOk 4
      ⟨243, 245, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_06_od4_74 :
    m9t10_06_odBoxOk 4
      ⟨245, 247, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_06_od4_75 :
    m9t10_06_odBoxOk 4
      ⟨247, 249, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_06_od4_76 :
    m9t10_06_odBoxOk 4
      ⟨249, 251, 32, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_06_od4_77 :
    m9t10_06_odBoxOk 4
      ⟨251, 253, 32, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_06_od4_78 :
    m9t10_06_odBoxOk 4
      ⟨253, 254, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_06_od4_79 :
    m9t10_06_odBoxOk 4
      ⟨254, 255, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_06_od4_80 :
    m9t10_06_odBoxOk 4
      ⟨255, 256, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_06_od4_81 :
    m9t10_06_odBoxOk 4
      ⟨256, 257, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_06_od4_82 :
    m9t10_06_odBoxOk 4
      ⟨257, 258, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_06_od4_83 :
    m9t10_06_odBoxOk 4
      ⟨258, 259, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_06_od4_84 :
    m9t10_06_odBoxOk 4
      ⟨259, 260, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_06_od4_85 :
    m9t10_06_odBoxOk 4
      ⟨260, 261, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_06_od4_86 :
    m9t10_06_odBoxOk 4
      ⟨261, 262, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_06_od4_87 :
    m9t10_06_odBoxOk 4
      ⟨131, 132, 16, 40, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_06_od4_88 :
    m9t10_06_odBoxOk 4
      ⟨132, 133, 16, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_06_od4_89 :
    m9t10_06_odBoxOk 4
      ⟨133, 134, 16, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_06_od4_90 :
    m9t10_06_odBoxOk 4
      ⟨134, 135, 16, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_06_od4_91 :
    m9t10_06_odBoxOk 4
      ⟨135, 136, 16, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_06_od4_92 :
    m9t10_06_odBoxOk 4
      ⟨136, 137, 16, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_06_od4_93 :
    m9t10_06_odBoxOk 4
      ⟨137, 138, 16, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_06_od4_94 :
    m9t10_06_odBoxOk 4
      ⟨138, 139, 16, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_06_od4_95 :
    m9t10_06_odBoxOk 4
      ⟨139, 140, 16, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_06_od4_96 :
    m9t10_06_odBoxOk 4
      ⟨140, 141, 16, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_06_od4_97 :
    m9t10_06_odBoxOk 4
      ⟨141, 142, 16, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_06_od4_98 :
    m9t10_06_odBoxOk 4
      ⟨142, 143, 16, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_06_od4_99 :
    m9t10_06_odBoxOk 4
      ⟨143, 144, 16, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_06_od4_100 :
    m9t10_06_odBoxOk 4
      ⟨144, 145, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_06_od4_101 :
    m9t10_06_odBoxOk 4
      ⟨145, 146, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_06_od4_102 :
    m9t10_06_odBoxOk 4
      ⟨146, 147, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_06_od4_103 :
    m9t10_06_odBoxOk 4
      ⟨147, 148, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_06_od4_104 :
    m9t10_06_odBoxOk 4
      ⟨148, 149, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_06_od4_105 :
    m9t10_06_odBoxOk 4
      ⟨149, 150, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_06_od4_106 :
    m9t10_06_odBoxOk 4
      ⟨150, 151, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_06_od4_107 :
    m9t10_06_odBoxOk 4
      ⟨151, 153, 16, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_06_od4_108 :
    m9t10_06_odBoxOk 4
      ⟨153, 155, 16, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_06_od4_109 :
    m9t10_06_odBoxOk 4
      ⟨155, 157, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_06_od4_110 :
    m9t10_06_odBoxOk 4
      ⟨157, 159, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_06_od4_111 :
    m9t10_06_odBoxOk 4
      ⟨159, 161, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_06_od4_112 :
    m9t10_06_odBoxOk 4
      ⟨161, 163, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_06_od4_113 :
    m9t10_06_odBoxOk 4
      ⟨163, 165, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_06_od4_114 :
    m9t10_06_odBoxOk 4
      ⟨165, 167, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_06_od4_115 :
    m9t10_06_odBoxOk 4
      ⟨167, 169, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_06_od4_116 :
    m9t10_06_odBoxOk 4
      ⟨169, 171, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_06_od4_117 :
    m9t10_06_odBoxOk 4
      ⟨171, 173, 16, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_06_od4_118 :
    m9t10_06_odBoxOk 4
      ⟨173, 175, 16, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_06_od4_119 :
    m9t10_06_odBoxOk 4
      ⟨175, 177, 16, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_06_od4_120 :
    m9t10_06_odBoxOk 4
      ⟨177, 181, 16, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_06_od4_121 :
    m9t10_06_odBoxOk 4
      ⟨181, 185, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_06_od4_122 :
    m9t10_06_odBoxOk 4
      ⟨185, 189, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_06_od4_123 :
    m9t10_06_odBoxOk 4
      ⟨189, 193, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_06_od4_124 :
    m9t10_06_odBoxOk 4
      ⟨193, 197, 16, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_06_od4_125 :
    m9t10_06_odBoxOk 4
      ⟨197, 201, 16, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_06_od4_126 :
    m9t10_06_odBoxOk 4
      ⟨201, 205, 16, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_06_od4_127 :
    m9t10_06_odBoxOk 4
      ⟨205, 209, 16, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_06_od4_128 :
    m9t10_06_odBoxOk 4
      ⟨209, 213, 16, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_06_od4_129 :
    m9t10_06_odBoxOk 4
      ⟨213, 217, 16, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_06_od4_130 :
    m9t10_06_odBoxOk 4
      ⟨217, 221, 16, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_06_od4_131 :
    m9t10_06_odBoxOk 4
      ⟨221, 225, 16, 35, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_06_od4_132 :
    m9t10_06_odBoxOk 4
      ⟨225, 229, 16, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_06_od4_133 :
    m9t10_06_odBoxOk 4
      ⟨229, 237, 16, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_06_od4_134 :
    m9t10_06_odBoxOk 4
      ⟨237, 245, 16, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_06_od4_135 :
    m9t10_06_odBoxOk 4
      ⟨245, 253, 16, 33, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_06_od4_136 :
    m9t10_06_odBoxOk 4
      ⟨253, 261, 16, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_06_od4_137 :
    m9t10_06_odBoxOk 4
      ⟨261, 269, 16, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_06_od4_138 :
    m9t10_06_odBoxOk 4
      ⟨269, 277, 16, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_06_od4_139 :
    m9t10_06_odBoxOk 4
      ⟨277, 285, 16, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_06_od4_140 :
    m9t10_06_odBoxOk 4
      ⟨285, 293, 16, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_06_od4_141 :
    m9t10_06_odBoxOk 4
      ⟨293, 301, 16, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_06_od4_142 :
    m9t10_06_odBoxOk 4
      ⟨301, 309, 16, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_06_od4_143 :
    m9t10_06_odBoxOk 4
      ⟨309, 317, 16, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_06_od4_144 :
    m9t10_06_odBoxOk 4
      ⟨317, 325, 16, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_06_od4_145 :
    m9t10_06_odBoxOk 4
      ⟨325, 341, 16, 28, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_06_od4_146 :
    m9t10_06_odBoxOk 4
      ⟨341, 357, 16, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_06_od4_147 :
    m9t10_06_odBoxOk 4
      ⟨357, 373, 16, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_06_od4_148 :
    m9t10_06_odBoxOk 4
      ⟨373, 389, 16, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_06_od4_149 :
    m9t10_06_odBoxOk 4
      ⟨389, 405, 16, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_06_od4_150 :
    m9t10_06_odBoxOk 4
      ⟨405, 421, 16, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_06_od4_151 :
    m9t10_06_odBoxOk 4
      ⟨421, 437, 16, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_06_od4_152 :
    m9t10_06_odBoxOk 4
      ⟨437, 453, 16, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_06_od4_153 :
    m9t10_06_odBoxOk 4
      ⟨453, 469, 16, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_06_od4_154 :
    m9t10_06_odBoxOk 4
      ⟨469, 485, 16, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_06_od4_155 :
    m9t10_06_odBoxOk 4
      ⟨485, 501, 16, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_06_od4_156 :
    m9t10_06_odBoxOk 4
      ⟨501, 517, 16, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_06_od4_157 :
    m9t10_06_odBoxOk 4
      ⟨517, 549, 16, 16, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_06_od4_158 :
    m9t10_06_odBoxOk 4
      ⟨549, 581, 16, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_06_od4_159 :
    m9t10_06_odBoxOk 4
      ⟨581, 613, 16, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_06_od4_160 :
    m9t10_06_odBoxOk 4
      ⟨613, 645, 16, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_06_od4_161 :
    m9t10_06_odBoxOk 4
      ⟨645, 677, 16, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_06_od4_162 :
    m9t10_06_odBoxOk 4
      ⟨677, 709, 16, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_06_od4_163 :
    m9t10_06_odBoxOk 4
      ⟨1418, 1477, 32, 4, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_06_od4_164 :
    m9t10_06_odBoxOk 4
      ⟨1477, 1536, 32, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_06_od4_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t10_06_pPos m9t10_06_pNeg m9t10_06_pPosCol m9t10_06_pNegCol
      1032 1034 2806 2807 2000 4
      48 1
      219 32 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t10_06_pPos m9t10_06_pNeg m9t10_06_pPosCol m9t10_06_pNegCol
      1032 1034 2806 2807 2000 4
      48 1
      5 1 (m9t10_06_od4_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_06_od4_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_06_od4_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_06_od4_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_06_od4_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_06_od4_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_06_od4_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_06_od4_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_06_od4_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_06_od4_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_06_od4_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_06_od4_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_06_od4_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_06_od4_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_06_od4_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_06_od4_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_06_od4_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_06_od4_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_06_od4_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_06_od4_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_06_od4_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_06_od4_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_06_od4_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_06_od4_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_06_od4_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_06_od4_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_06_od4_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_06_od4_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_06_od4_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_06_od4_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_06_od4_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_06_od4_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_06_od4_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_06_od4_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_06_od4_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_06_od4_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_06_od4_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_06_od4_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_06_od4_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_06_od4_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_06_od4_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_06_od4_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_06_od4_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_06_od4_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_06_od4_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_06_od4_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_06_od4_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_06_od4_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_06_od4_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_06_od4_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_06_od4_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_06_od4_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_06_od4_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_06_od4_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_06_od4_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_06_od4_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_06_od4_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_06_od4_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_06_od4_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_06_od4_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_06_od4_59 <|
  hr
private theorem m9t10_06_od4_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t10_06_pPos m9t10_06_pNeg m9t10_06_pPosCol m9t10_06_pNegCol
      1032 1034 2806 2807 2000 4
      48 1
      177 16 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t10_06_pPos m9t10_06_pNeg m9t10_06_pPosCol m9t10_06_pNegCol
      1032 1034 2806 2807 2000 4
      48 1
      219 32 (m9t10_06_od4_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_06_od4_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_06_od4_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_06_od4_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_06_od4_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_06_od4_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_06_od4_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_06_od4_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_06_od4_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_06_od4_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_06_od4_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_06_od4_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_06_od4_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_06_od4_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_06_od4_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_06_od4_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_06_od4_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_06_od4_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_06_od4_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_06_od4_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_06_od4_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_06_od4_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_06_od4_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_06_od4_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_06_od4_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_06_od4_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_06_od4_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_06_od4_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_06_od4_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_06_od4_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_06_od4_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_06_od4_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_06_od4_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_06_od4_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_06_od4_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_06_od4_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_06_od4_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_06_od4_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_06_od4_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_06_od4_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_06_od4_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_06_od4_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_06_od4_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_06_od4_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_06_od4_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_06_od4_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_06_od4_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_06_od4_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_06_od4_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_06_od4_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_06_od4_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_06_od4_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_06_od4_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_06_od4_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_06_od4_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_06_od4_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_06_od4_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_06_od4_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_06_od4_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_06_od4_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_06_od4_119 <|
  hr
private theorem m9t10_06_od4_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t10_06_pPos m9t10_06_pNeg m9t10_06_pPosCol m9t10_06_pNegCol
      1032 1034 2806 2807 2000 4
      48 1
      177 16 m9t10_06_od4_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_06_od4_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_06_od4_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_06_od4_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_06_od4_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_06_od4_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_06_od4_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_06_od4_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_06_od4_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_06_od4_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_06_od4_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_06_od4_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_06_od4_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_06_od4_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_06_od4_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_06_od4_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_06_od4_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_06_od4_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_06_od4_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_06_od4_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_06_od4_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_06_od4_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_06_od4_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_06_od4_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_06_od4_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_06_od4_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_06_od4_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_06_od4_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_06_od4_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_06_od4_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_06_od4_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_06_od4_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_06_od4_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_06_od4_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_06_od4_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_06_od4_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_06_od4_155 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_06_od4_156 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_06_od4_157 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_06_od4_158 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_06_od4_159 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_06_od4_160 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_06_od4_161 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_06_od4_162 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_06_od4_163 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_06_od4_164 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m9t10_06_od4_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t10_06_pPos m9t10_06_pNeg m9t10_06_pPosCol m9t10_06_pNegCol
      1032 1034 2806 2807 2000 4
      48 1
      5 1 m9t10_06_od4_boxes = true :=
  m9t10_06_od4_ok_s0 <|
  m9t10_06_od4_ok_s1 <|
  m9t10_06_od4_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
