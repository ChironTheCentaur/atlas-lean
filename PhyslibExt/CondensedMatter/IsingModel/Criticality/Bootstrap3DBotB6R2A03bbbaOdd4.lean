/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R2A03bbbaCore

/-!
# Mixed Odd Chunk 4 for `[0.517613,0.5177]x[1.39825,1.398375]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [4..4]` for `b6r2a_03bbba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b6r2a_03bbba_od4_0 :
    b6r2a_03bbba_odBoxOk 4
      ⟨160, 161, 32, 43, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbba_od4_1 :
    b6r2a_03bbba_odBoxOk 4
      ⟨161, 163, 32, 43, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbba_od4_2 :
    b6r2a_03bbba_odBoxOk 4
      ⟨163, 165, 32, 43, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbba_od4_3 :
    b6r2a_03bbba_odBoxOk 4
      ⟨165, 167, 32, 43, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbba_od4_4 :
    b6r2a_03bbba_odBoxOk 4
      ⟨167, 169, 32, 43, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbba_od4_5 :
    b6r2a_03bbba_odBoxOk 4
      ⟨169, 171, 32, 43, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbba_od4_6 :
    b6r2a_03bbba_odBoxOk 4
      ⟨171, 173, 32, 43, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbba_od4_7 :
    b6r2a_03bbba_odBoxOk 4
      ⟨173, 175, 32, 43, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbba_od4_8 :
    b6r2a_03bbba_odBoxOk 4
      ⟨175, 177, 32, 43, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbba_od4_9 :
    b6r2a_03bbba_odBoxOk 4
      ⟨177, 179, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbba_od4_10 :
    b6r2a_03bbba_odBoxOk 4
      ⟨179, 181, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbba_od4_11 :
    b6r2a_03bbba_odBoxOk 4
      ⟨181, 183, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbba_od4_12 :
    b6r2a_03bbba_odBoxOk 4
      ⟨183, 184, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbba_od4_13 :
    b6r2a_03bbba_odBoxOk 4
      ⟨184, 185, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbba_od4_14 :
    b6r2a_03bbba_odBoxOk 4
      ⟨185, 186, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbba_od4_15 :
    b6r2a_03bbba_odBoxOk 4
      ⟨186, 187, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbba_od4_16 :
    b6r2a_03bbba_odBoxOk 4
      ⟨187, 188, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbba_od4_17 :
    b6r2a_03bbba_odBoxOk 4
      ⟨188, 189, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbba_od4_18 :
    b6r2a_03bbba_odBoxOk 4
      ⟨189, 190, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbba_od4_19 :
    b6r2a_03bbba_odBoxOk 4
      ⟨190, 191, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbba_od4_20 :
    b6r2a_03bbba_odBoxOk 4
      ⟨191, 192, 32, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbba_od4_21 :
    b6r2a_03bbba_odBoxOk 4
      ⟨384, 385, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbba_od4_22 :
    b6r2a_03bbba_odBoxOk 4
      ⟨385, 386, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbba_od4_23 :
    b6r2a_03bbba_odBoxOk 4
      ⟨386, 387, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbba_od4_24 :
    b6r2a_03bbba_odBoxOk 4
      ⟨387, 388, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbba_od4_25 :
    b6r2a_03bbba_odBoxOk 4
      ⟨388, 389, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbba_od4_26 :
    b6r2a_03bbba_odBoxOk 4
      ⟨778, 779, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbba_od4_27 :
    b6r2a_03bbba_odBoxOk 4
      ⟨779, 780, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbba_od4_28 :
    b6r2a_03bbba_odBoxOk 4
      ⟨780, 781, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbba_od4_29 :
    b6r2a_03bbba_odBoxOk 4
      ⟨781, 782, 128, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbba_od4_30 :
    b6r2a_03bbba_odBoxOk 4
      ⟨1564, 1565, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbba_od4_31 :
    b6r2a_03bbba_odBoxOk 4
      ⟨1565, 1566, 256, 48, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbba_od4_32 :
    b6r2a_03bbba_odBoxOk 4
      ⟨1566, 1567, 256, 48, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbba_od4_33 :
    b6r2a_03bbba_odBoxOk 4
      ⟨1567, 1568, 256, 48, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbba_od4_34 :
    b6r2a_03bbba_odBoxOk 4
      ⟨1568, 1569, 256, 48, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbba_od4_35 :
    b6r2a_03bbba_odBoxOk 4
      ⟨1569, 1570, 256, 48, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbba_od4_36 :
    b6r2a_03bbba_odBoxOk 4
      ⟨785, 786, 128, 42, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbba_od4_37 :
    b6r2a_03bbba_odBoxOk 4
      ⟨786, 787, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbba_od4_38 :
    b6r2a_03bbba_odBoxOk 4
      ⟨787, 788, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbba_od4_39 :
    b6r2a_03bbba_odBoxOk 4
      ⟨394, 395, 64, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbba_od4_40 :
    b6r2a_03bbba_odBoxOk 4
      ⟨395, 396, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbba_od4_41 :
    b6r2a_03bbba_odBoxOk 4
      ⟨396, 397, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbba_od4_42 :
    b6r2a_03bbba_odBoxOk 4
      ⟨397, 398, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbba_od4_43 :
    b6r2a_03bbba_odBoxOk 4
      ⟨199, 200, 32, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbba_od4_44 :
    b6r2a_03bbba_odBoxOk 4
      ⟨200, 201, 32, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbba_od4_45 :
    b6r2a_03bbba_odBoxOk 4
      ⟨201, 202, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbba_od4_46 :
    b6r2a_03bbba_odBoxOk 4
      ⟨202, 203, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbba_od4_47 :
    b6r2a_03bbba_odBoxOk 4
      ⟨203, 204, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbba_od4_48 :
    b6r2a_03bbba_odBoxOk 4
      ⟨204, 205, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbba_od4_49 :
    b6r2a_03bbba_odBoxOk 4
      ⟨205, 207, 32, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbba_od4_50 :
    b6r2a_03bbba_odBoxOk 4
      ⟨207, 209, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbba_od4_51 :
    b6r2a_03bbba_odBoxOk 4
      ⟨209, 211, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbba_od4_52 :
    b6r2a_03bbba_odBoxOk 4
      ⟨211, 213, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbba_od4_53 :
    b6r2a_03bbba_odBoxOk 4
      ⟨213, 215, 32, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbba_od4_54 :
    b6r2a_03bbba_odBoxOk 4
      ⟨215, 217, 32, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbba_od4_55 :
    b6r2a_03bbba_odBoxOk 4
      ⟨217, 219, 32, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbba_od4_56 :
    b6r2a_03bbba_odBoxOk 4
      ⟨219, 221, 32, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbba_od4_57 :
    b6r2a_03bbba_odBoxOk 4
      ⟨221, 223, 32, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbba_od4_58 :
    b6r2a_03bbba_odBoxOk 4
      ⟨223, 225, 32, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbba_od4_59 :
    b6r2a_03bbba_odBoxOk 4
      ⟨225, 229, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbba_od4_60 :
    b6r2a_03bbba_odBoxOk 4
      ⟨229, 233, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbba_od4_61 :
    b6r2a_03bbba_odBoxOk 4
      ⟨233, 237, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbba_od4_62 :
    b6r2a_03bbba_odBoxOk 4
      ⟨237, 241, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbba_od4_63 :
    b6r2a_03bbba_odBoxOk 4
      ⟨241, 245, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbba_od4_64 :
    b6r2a_03bbba_odBoxOk 4
      ⟨245, 249, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbba_od4_65 :
    b6r2a_03bbba_odBoxOk 4
      ⟨249, 253, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbba_od4_66 :
    b6r2a_03bbba_odBoxOk 4
      ⟨253, 257, 32, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbba_od4_67 :
    b6r2a_03bbba_odBoxOk 4
      ⟨257, 261, 32, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbba_od4_68 :
    b6r2a_03bbba_odBoxOk 4
      ⟨261, 265, 32, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbba_od4_69 :
    b6r2a_03bbba_odBoxOk 4
      ⟨265, 269, 32, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbba_od4_70 :
    b6r2a_03bbba_odBoxOk 4
      ⟨269, 273, 32, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbba_od4_71 :
    b6r2a_03bbba_odBoxOk 4
      ⟨273, 277, 32, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbba_od4_72 :
    b6r2a_03bbba_odBoxOk 4
      ⟨277, 281, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbba_od4_73 :
    b6r2a_03bbba_odBoxOk 4
      ⟨281, 285, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbba_od4_74 :
    b6r2a_03bbba_odBoxOk 4
      ⟨285, 289, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbba_od4_75 :
    b6r2a_03bbba_odBoxOk 4
      ⟨289, 293, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbba_od4_76 :
    b6r2a_03bbba_odBoxOk 4
      ⟨293, 297, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbba_od4_77 :
    b6r2a_03bbba_odBoxOk 4
      ⟨297, 301, 32, 39, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbba_od4_78 :
    b6r2a_03bbba_odBoxOk 4
      ⟨301, 303, 32, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbba_od4_79 :
    b6r2a_03bbba_odBoxOk 4
      ⟨303, 305, 32, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbba_od4_80 :
    b6r2a_03bbba_odBoxOk 4
      ⟨305, 307, 32, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbba_od4_81 :
    b6r2a_03bbba_odBoxOk 4
      ⟨307, 309, 32, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbba_od4_82 :
    b6r2a_03bbba_odBoxOk 4
      ⟨309, 311, 32, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbba_od4_83 :
    b6r2a_03bbba_odBoxOk 4
      ⟨311, 313, 32, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbba_od4_84 :
    b6r2a_03bbba_odBoxOk 4
      ⟨313, 315, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbba_od4_85 :
    b6r2a_03bbba_odBoxOk 4
      ⟨315, 317, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbba_od4_86 :
    b6r2a_03bbba_odBoxOk 4
      ⟨317, 319, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbba_od4_87 :
    b6r2a_03bbba_odBoxOk 4
      ⟨319, 321, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbba_od4_88 :
    b6r2a_03bbba_odBoxOk 4
      ⟨321, 323, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbba_od4_89 :
    b6r2a_03bbba_odBoxOk 4
      ⟨323, 325, 32, 38, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbba_od4_90 :
    b6r2a_03bbba_odBoxOk 4
      ⟨325, 326, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbba_od4_91 :
    b6r2a_03bbba_odBoxOk 4
      ⟨326, 327, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbba_od4_92 :
    b6r2a_03bbba_odBoxOk 4
      ⟨327, 328, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbba_od4_93 :
    b6r2a_03bbba_odBoxOk 4
      ⟨328, 329, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbba_od4_94 :
    b6r2a_03bbba_odBoxOk 4
      ⟨329, 330, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbba_od4_95 :
    b6r2a_03bbba_odBoxOk 4
      ⟨330, 331, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbba_od4_96 :
    b6r2a_03bbba_odBoxOk 4
      ⟨331, 332, 32, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbba_od4_97 :
    b6r2a_03bbba_odBoxOk 4
      ⟨332, 333, 32, 38, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbba_od4_98 :
    b6r2a_03bbba_odBoxOk 4
      ⟨666, 667, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbba_od4_99 :
    b6r2a_03bbba_odBoxOk 4
      ⟨667, 668, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbba_od4_100 :
    b6r2a_03bbba_odBoxOk 4
      ⟨668, 669, 64, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbba_od4_101 :
    b6r2a_03bbba_odBoxOk 4
      ⟨669, 670, 64, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbba_od4_102 :
    b6r2a_03bbba_odBoxOk 4
      ⟨670, 671, 64, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbba_od4_103 :
    b6r2a_03bbba_odBoxOk 4
      ⟨671, 672, 64, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbba_od4_104 :
    b6r2a_03bbba_odBoxOk 4
      ⟨672, 673, 64, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbba_od4_105 :
    b6r2a_03bbba_odBoxOk 4
      ⟨673, 674, 64, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbba_od4_106 :
    b6r2a_03bbba_odBoxOk 4
      ⟨674, 675, 64, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbba_od4_107 :
    b6r2a_03bbba_odBoxOk 4
      ⟨675, 676, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbba_od4_108 :
    b6r2a_03bbba_odBoxOk 4
      ⟨676, 677, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbba_od4_109 :
    b6r2a_03bbba_odBoxOk 4
      ⟨677, 678, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbba_od4_110 :
    b6r2a_03bbba_odBoxOk 4
      ⟨339, 340, 32, 38, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbba_od4_111 :
    b6r2a_03bbba_odBoxOk 4
      ⟨340, 341, 32, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbba_od4_112 :
    b6r2a_03bbba_odBoxOk 4
      ⟨341, 342, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbba_od4_113 :
    b6r2a_03bbba_odBoxOk 4
      ⟨342, 343, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbba_od4_114 :
    b6r2a_03bbba_odBoxOk 4
      ⟨343, 344, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbba_od4_115 :
    b6r2a_03bbba_odBoxOk 4
      ⟨344, 345, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbba_od4_116 :
    b6r2a_03bbba_odBoxOk 4
      ⟨345, 346, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbba_od4_117 :
    b6r2a_03bbba_odBoxOk 4
      ⟨173, 174, 16, 38, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbba_od4_118 :
    b6r2a_03bbba_odBoxOk 4
      ⟨174, 175, 16, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbba_od4_119 :
    b6r2a_03bbba_odBoxOk 4
      ⟨175, 176, 16, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbba_od4_120 :
    b6r2a_03bbba_odBoxOk 4
      ⟨176, 177, 16, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbba_od4_121 :
    b6r2a_03bbba_odBoxOk 4
      ⟨177, 178, 16, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbba_od4_122 :
    b6r2a_03bbba_odBoxOk 4
      ⟨178, 179, 16, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbba_od4_123 :
    b6r2a_03bbba_odBoxOk 4
      ⟨179, 180, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbba_od4_124 :
    b6r2a_03bbba_odBoxOk 4
      ⟨180, 181, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbba_od4_125 :
    b6r2a_03bbba_odBoxOk 4
      ⟨181, 182, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbba_od4_126 :
    b6r2a_03bbba_odBoxOk 4
      ⟨91, 92, 8, 37, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbba_od4_127 :
    b6r2a_03bbba_odBoxOk 4
      ⟨92, 93, 8, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbba_od4_128 :
    b6r2a_03bbba_odBoxOk 4
      ⟨93, 94, 8, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbba_od4_129 :
    b6r2a_03bbba_odBoxOk 4
      ⟨94, 95, 8, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbba_od4_130 :
    b6r2a_03bbba_odBoxOk 4
      ⟨95, 96, 8, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbba_od4_131 :
    b6r2a_03bbba_odBoxOk 4
      ⟨96, 97, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbba_od4_132 :
    b6r2a_03bbba_odBoxOk 4
      ⟨97, 98, 8, 36, 9, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbba_od4_133 :
    b6r2a_03bbba_odBoxOk 4
      ⟨98, 99, 8, 36, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbba_od4_134 :
    b6r2a_03bbba_odBoxOk 4
      ⟨99, 100, 8, 36, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbba_od4_135 :
    b6r2a_03bbba_odBoxOk 4
      ⟨100, 101, 8, 36, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbba_od4_136 :
    b6r2a_03bbba_odBoxOk 4
      ⟨101, 102, 8, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbba_od4_137 :
    b6r2a_03bbba_odBoxOk 4
      ⟨102, 103, 8, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbba_od4_138 :
    b6r2a_03bbba_odBoxOk 4
      ⟨103, 105, 8, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbba_od4_139 :
    b6r2a_03bbba_odBoxOk 4
      ⟨105, 107, 8, 35, 9, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbba_od4_140 :
    b6r2a_03bbba_odBoxOk 4
      ⟨107, 109, 8, 35, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbba_od4_141 :
    b6r2a_03bbba_odBoxOk 4
      ⟨109, 111, 8, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbba_od4_142 :
    b6r2a_03bbba_odBoxOk 4
      ⟨111, 113, 8, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbba_od4_143 :
    b6r2a_03bbba_odBoxOk 4
      ⟨113, 115, 8, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbba_od4_144 :
    b6r2a_03bbba_odBoxOk 4
      ⟨115, 117, 8, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbba_od4_145 :
    b6r2a_03bbba_odBoxOk 4
      ⟨117, 119, 8, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbba_od4_146 :
    b6r2a_03bbba_odBoxOk 4
      ⟨119, 121, 8, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbba_od4_147 :
    b6r2a_03bbba_odBoxOk 4
      ⟨121, 123, 8, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbba_od4_148 :
    b6r2a_03bbba_odBoxOk 4
      ⟨123, 125, 8, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbba_od4_149 :
    b6r2a_03bbba_odBoxOk 4
      ⟨125, 127, 8, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbba_od4_150 :
    b6r2a_03bbba_odBoxOk 4
      ⟨127, 129, 8, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbba_od4_151 :
    b6r2a_03bbba_odBoxOk 4
      ⟨129, 131, 8, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbba_od4_152 :
    b6r2a_03bbba_odBoxOk 4
      ⟨131, 135, 8, 32, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbba_od4_153 :
    b6r2a_03bbba_odBoxOk 4
      ⟨135, 139, 8, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbba_od4_154 :
    b6r2a_03bbba_odBoxOk 4
      ⟨139, 143, 8, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbba_od4_155 :
    b6r2a_03bbba_odBoxOk 4
      ⟨143, 147, 8, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbba_od4_156 :
    b6r2a_03bbba_odBoxOk 4
      ⟨147, 151, 8, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbba_od4_157 :
    b6r2a_03bbba_odBoxOk 4
      ⟨151, 155, 8, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbba_od4_158 :
    b6r2a_03bbba_odBoxOk 4
      ⟨155, 159, 8, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbba_od4_159 :
    b6r2a_03bbba_odBoxOk 4
      ⟨159, 163, 8, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbba_od4_160 :
    b6r2a_03bbba_odBoxOk 4
      ⟨163, 167, 8, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbba_od4_161 :
    b6r2a_03bbba_odBoxOk 4
      ⟨167, 171, 8, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbba_od4_162 :
    b6r2a_03bbba_odBoxOk 4
      ⟨171, 175, 8, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbba_od4_163 :
    b6r2a_03bbba_odBoxOk 4
      ⟨175, 179, 8, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbba_od4_164 :
    b6r2a_03bbba_odBoxOk 4
      ⟨179, 183, 8, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbba_od4_165 :
    b6r2a_03bbba_odBoxOk 4
      ⟨183, 187, 8, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbba_od4_166 :
    b6r2a_03bbba_odBoxOk 4
      ⟨187, 191, 8, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbba_od4_167 :
    b6r2a_03bbba_odBoxOk 4
      ⟨191, 195, 8, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbba_od4_168 :
    b6r2a_03bbba_odBoxOk 4
      ⟨195, 203, 8, 24, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbba_od4_169 :
    b6r2a_03bbba_odBoxOk 4
      ⟨203, 211, 8, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbba_od4_170 :
    b6r2a_03bbba_odBoxOk 4
      ⟨211, 219, 8, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbba_od4_171 :
    b6r2a_03bbba_odBoxOk 4
      ⟨219, 227, 8, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbba_od4_172 :
    b6r2a_03bbba_odBoxOk 4
      ⟨227, 235, 8, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbba_od4_173 :
    b6r2a_03bbba_odBoxOk 4
      ⟨235, 243, 8, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbba_od4_174 :
    b6r2a_03bbba_odBoxOk 4
      ⟨243, 251, 8, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbba_od4_175 :
    b6r2a_03bbba_odBoxOk 4
      ⟨251, 259, 8, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbba_od4_176 :
    b6r2a_03bbba_odBoxOk 4
      ⟨259, 267, 8, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbba_od4_177 :
    b6r2a_03bbba_odBoxOk 4
      ⟨267, 275, 8, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbba_od4_178 :
    b6r2a_03bbba_odBoxOk 4
      ⟨275, 283, 8, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbba_od4_179 :
    b6r2a_03bbba_odBoxOk 4
      ⟨283, 291, 8, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbba_od4_180 :
    b6r2a_03bbba_odBoxOk 4
      ⟨291, 299, 8, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbba_od4_181 :
    b6r2a_03bbba_odBoxOk 4
      ⟨299, 307, 8, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbba_od4_182 :
    b6r2a_03bbba_odBoxOk 4
      ⟨307, 315, 8, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbba_od4_183 :
    b6r2a_03bbba_odBoxOk 4
      ⟨315, 323, 8, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbba_od4_184 :
    b6r2a_03bbba_odBoxOk 4
      ⟨323, 331, 8, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbba_od4_185 :
    b6r2a_03bbba_odBoxOk 4
      ⟨331, 339, 8, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbba_od4_186 :
    b6r2a_03bbba_odBoxOk 4
      ⟨339, 355, 8, 6, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbba_od4_187 :
    b6r2a_03bbba_odBoxOk 4
      ⟨710, 739, 16, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbba_od4_188 :
    b6r2a_03bbba_odBoxOk 4
      ⟨739, 768, 16, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbba_od4_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r2a_03bbba_pPos b6r2a_03bbba_pNeg b6r2a_03bbba_pPosCol b6r2a_03bbba_pNegCol
      41409 41416 111860 111870 80000 4
      48 1
      229 32 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r2a_03bbba_pPos b6r2a_03bbba_pNeg b6r2a_03bbba_pPosCol b6r2a_03bbba_pNegCol
      41409 41416 111860 111870 80000 4
      48 1
      5 1 (b6r2a_03bbba_od4_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbba_od4_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbba_od4_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbba_od4_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbba_od4_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbba_od4_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbba_od4_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbba_od4_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbba_od4_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbba_od4_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbba_od4_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbba_od4_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbba_od4_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbba_od4_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbba_od4_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbba_od4_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbba_od4_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbba_od4_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbba_od4_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbba_od4_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbba_od4_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbba_od4_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbba_od4_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbba_od4_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbba_od4_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbba_od4_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbba_od4_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbba_od4_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbba_od4_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbba_od4_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbba_od4_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbba_od4_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbba_od4_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbba_od4_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbba_od4_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbba_od4_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbba_od4_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbba_od4_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbba_od4_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbba_od4_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbba_od4_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbba_od4_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbba_od4_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbba_od4_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbba_od4_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbba_od4_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbba_od4_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbba_od4_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbba_od4_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbba_od4_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbba_od4_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbba_od4_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbba_od4_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbba_od4_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbba_od4_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbba_od4_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbba_od4_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbba_od4_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbba_od4_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbba_od4_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbba_od4_59 <|
  hr
private theorem b6r2a_03bbba_od4_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r2a_03bbba_pPos b6r2a_03bbba_pNeg b6r2a_03bbba_pPosCol b6r2a_03bbba_pNegCol
      41409 41416 111860 111870 80000 4
      48 1
      176 16 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r2a_03bbba_pPos b6r2a_03bbba_pNeg b6r2a_03bbba_pPosCol b6r2a_03bbba_pNegCol
      41409 41416 111860 111870 80000 4
      48 1
      229 32 (b6r2a_03bbba_od4_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbba_od4_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbba_od4_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbba_od4_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbba_od4_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbba_od4_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbba_od4_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbba_od4_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbba_od4_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbba_od4_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbba_od4_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbba_od4_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbba_od4_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbba_od4_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbba_od4_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbba_od4_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbba_od4_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbba_od4_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbba_od4_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbba_od4_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbba_od4_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbba_od4_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbba_od4_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbba_od4_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbba_od4_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbba_od4_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbba_od4_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbba_od4_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbba_od4_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbba_od4_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbba_od4_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbba_od4_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbba_od4_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbba_od4_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbba_od4_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbba_od4_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbba_od4_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbba_od4_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbba_od4_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbba_od4_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbba_od4_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbba_od4_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbba_od4_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbba_od4_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbba_od4_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbba_od4_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbba_od4_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbba_od4_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbba_od4_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbba_od4_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbba_od4_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbba_od4_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbba_od4_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbba_od4_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbba_od4_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbba_od4_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbba_od4_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbba_od4_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbba_od4_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbba_od4_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbba_od4_119 <|
  hr
private theorem b6r2a_03bbba_od4_ok_s2 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r2a_03bbba_pPos b6r2a_03bbba_pNeg b6r2a_03bbba_pPosCol b6r2a_03bbba_pNegCol
      41409 41416 111860 111870 80000 4
      48 1
      291 8 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r2a_03bbba_pPos b6r2a_03bbba_pNeg b6r2a_03bbba_pPosCol b6r2a_03bbba_pNegCol
      41409 41416 111860 111870 80000 4
      48 1
      176 16 (b6r2a_03bbba_od4_boxes_c2 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbba_od4_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbba_od4_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbba_od4_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbba_od4_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbba_od4_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbba_od4_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbba_od4_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbba_od4_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbba_od4_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbba_od4_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbba_od4_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbba_od4_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbba_od4_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbba_od4_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbba_od4_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbba_od4_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbba_od4_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbba_od4_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbba_od4_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbba_od4_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbba_od4_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbba_od4_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbba_od4_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbba_od4_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbba_od4_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbba_od4_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbba_od4_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbba_od4_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbba_od4_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbba_od4_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbba_od4_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbba_od4_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbba_od4_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbba_od4_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbba_od4_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbba_od4_155 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbba_od4_156 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbba_od4_157 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbba_od4_158 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbba_od4_159 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbba_od4_160 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbba_od4_161 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbba_od4_162 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbba_od4_163 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbba_od4_164 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbba_od4_165 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbba_od4_166 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbba_od4_167 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbba_od4_168 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbba_od4_169 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbba_od4_170 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbba_od4_171 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbba_od4_172 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbba_od4_173 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbba_od4_174 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbba_od4_175 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbba_od4_176 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbba_od4_177 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbba_od4_178 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbba_od4_179 <|
  hr
private theorem b6r2a_03bbba_od4_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r2a_03bbba_pPos b6r2a_03bbba_pNeg b6r2a_03bbba_pPosCol b6r2a_03bbba_pNegCol
      41409 41416 111860 111870 80000 4
      48 1
      291 8 b6r2a_03bbba_od4_boxes_c3 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbba_od4_180 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbba_od4_181 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbba_od4_182 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbba_od4_183 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbba_od4_184 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbba_od4_185 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbba_od4_186 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbba_od4_187 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbba_od4_188 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem b6r2a_03bbba_od4_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r2a_03bbba_pPos b6r2a_03bbba_pNeg b6r2a_03bbba_pPosCol b6r2a_03bbba_pNegCol
      41409 41416 111860 111870 80000 4
      48 1
      5 1 b6r2a_03bbba_od4_boxes = true :=
  b6r2a_03bbba_od4_ok_s0 <|
  b6r2a_03bbba_od4_ok_s1 <|
  b6r2a_03bbba_od4_ok_s2 <|
  b6r2a_03bbba_od4_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
