/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T1001Core

/-!
# Mixed Odd Chunk 4 for `[0.515,0.516]x[1.4025,1.403]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [4..4]` for `m9t10_01` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9t10_01_od4_0 :
    m9t10_01_odBoxOk 4
      ⟨40, 41, 8, 43, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9t10_01_od4_1 :
    m9t10_01_odBoxOk 4
      ⟨41, 42, 8, 43, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m9t10_01_od4_2 :
    m9t10_01_odBoxOk 4
      ⟨84, 85, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9t10_01_od4_3 :
    m9t10_01_odBoxOk 4
      ⟨85, 86, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9t10_01_od4_4 :
    m9t10_01_odBoxOk 4
      ⟨86, 87, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9t10_01_od4_5 :
    m9t10_01_odBoxOk 4
      ⟨87, 88, 16, 43, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9t10_01_od4_6 :
    m9t10_01_odBoxOk 4
      ⟨176, 177, 32, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od4_7 :
    m9t10_01_odBoxOk 4
      ⟨177, 178, 32, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od4_8 :
    m9t10_01_odBoxOk 4
      ⟨178, 179, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od4_9 :
    m9t10_01_odBoxOk 4
      ⟨179, 180, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od4_10 :
    m9t10_01_odBoxOk 4
      ⟨180, 181, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od4_11 :
    m9t10_01_odBoxOk 4
      ⟨181, 182, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od4_12 :
    m9t10_01_odBoxOk 4
      ⟨182, 183, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od4_13 :
    m9t10_01_odBoxOk 4
      ⟨183, 184, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od4_14 :
    m9t10_01_odBoxOk 4
      ⟨184, 185, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od4_15 :
    m9t10_01_odBoxOk 4
      ⟨185, 186, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od4_16 :
    m9t10_01_odBoxOk 4
      ⟨186, 187, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od4_17 :
    m9t10_01_odBoxOk 4
      ⟨187, 188, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od4_18 :
    m9t10_01_odBoxOk 4
      ⟨188, 189, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od4_19 :
    m9t10_01_odBoxOk 4
      ⟨189, 190, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od4_20 :
    m9t10_01_odBoxOk 4
      ⟨190, 191, 32, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od4_21 :
    m9t10_01_odBoxOk 4
      ⟨382, 383, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od4_22 :
    m9t10_01_odBoxOk 4
      ⟨383, 384, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od4_23 :
    m9t10_01_odBoxOk 4
      ⟨384, 385, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od4_24 :
    m9t10_01_odBoxOk 4
      ⟨385, 386, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od4_25 :
    m9t10_01_odBoxOk 4
      ⟨386, 387, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od4_26 :
    m9t10_01_odBoxOk 4
      ⟨387, 388, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od4_27 :
    m9t10_01_odBoxOk 4
      ⟨388, 389, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od4_28 :
    m9t10_01_odBoxOk 4
      ⟨389, 390, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od4_29 :
    m9t10_01_odBoxOk 4
      ⟨390, 391, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od4_30 :
    m9t10_01_odBoxOk 4
      ⟨391, 392, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od4_31 :
    m9t10_01_odBoxOk 4
      ⟨392, 393, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od4_32 :
    m9t10_01_odBoxOk 4
      ⟨393, 394, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od4_33 :
    m9t10_01_odBoxOk 4
      ⟨394, 395, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od4_34 :
    m9t10_01_odBoxOk 4
      ⟨395, 396, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od4_35 :
    m9t10_01_odBoxOk 4
      ⟨198, 199, 32, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od4_36 :
    m9t10_01_odBoxOk 4
      ⟨199, 200, 32, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od4_37 :
    m9t10_01_odBoxOk 4
      ⟨200, 201, 32, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od4_38 :
    m9t10_01_odBoxOk 4
      ⟨201, 202, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od4_39 :
    m9t10_01_odBoxOk 4
      ⟨202, 203, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od4_40 :
    m9t10_01_odBoxOk 4
      ⟨203, 204, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od4_41 :
    m9t10_01_odBoxOk 4
      ⟨204, 205, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od4_42 :
    m9t10_01_odBoxOk 4
      ⟨205, 206, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od4_43 :
    m9t10_01_odBoxOk 4
      ⟨206, 207, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od4_44 :
    m9t10_01_odBoxOk 4
      ⟨207, 208, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od4_45 :
    m9t10_01_odBoxOk 4
      ⟨208, 209, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od4_46 :
    m9t10_01_odBoxOk 4
      ⟨209, 210, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od4_47 :
    m9t10_01_odBoxOk 4
      ⟨210, 211, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od4_48 :
    m9t10_01_odBoxOk 4
      ⟨211, 212, 32, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od4_49 :
    m9t10_01_odBoxOk 4
      ⟨212, 213, 32, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od4_50 :
    m9t10_01_odBoxOk 4
      ⟨213, 214, 32, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od4_51 :
    m9t10_01_odBoxOk 4
      ⟨214, 215, 32, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od4_52 :
    m9t10_01_odBoxOk 4
      ⟨215, 216, 32, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od4_53 :
    m9t10_01_odBoxOk 4
      ⟨216, 217, 32, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od4_54 :
    m9t10_01_odBoxOk 4
      ⟨217, 218, 32, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od4_55 :
    m9t10_01_odBoxOk 4
      ⟨218, 219, 32, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od4_56 :
    m9t10_01_odBoxOk 4
      ⟨219, 221, 32, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od4_57 :
    m9t10_01_odBoxOk 4
      ⟨221, 223, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od4_58 :
    m9t10_01_odBoxOk 4
      ⟨223, 225, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od4_59 :
    m9t10_01_odBoxOk 4
      ⟨225, 227, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od4_60 :
    m9t10_01_odBoxOk 4
      ⟨227, 229, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od4_61 :
    m9t10_01_odBoxOk 4
      ⟨229, 231, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od4_62 :
    m9t10_01_odBoxOk 4
      ⟨231, 233, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od4_63 :
    m9t10_01_odBoxOk 4
      ⟨233, 235, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od4_64 :
    m9t10_01_odBoxOk 4
      ⟨235, 237, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od4_65 :
    m9t10_01_odBoxOk 4
      ⟨237, 239, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od4_66 :
    m9t10_01_odBoxOk 4
      ⟨239, 241, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od4_67 :
    m9t10_01_odBoxOk 4
      ⟨241, 243, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od4_68 :
    m9t10_01_odBoxOk 4
      ⟨243, 245, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od4_69 :
    m9t10_01_odBoxOk 4
      ⟨245, 247, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od4_70 :
    m9t10_01_odBoxOk 4
      ⟨247, 249, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od4_71 :
    m9t10_01_odBoxOk 4
      ⟨249, 251, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od4_72 :
    m9t10_01_odBoxOk 4
      ⟨251, 253, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od4_73 :
    m9t10_01_odBoxOk 4
      ⟨253, 255, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od4_74 :
    m9t10_01_odBoxOk 4
      ⟨255, 257, 32, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od4_75 :
    m9t10_01_odBoxOk 4
      ⟨257, 259, 32, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od4_76 :
    m9t10_01_odBoxOk 4
      ⟨259, 261, 32, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od4_77 :
    m9t10_01_odBoxOk 4
      ⟨261, 263, 32, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od4_78 :
    m9t10_01_odBoxOk 4
      ⟨263, 265, 32, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od4_79 :
    m9t10_01_odBoxOk 4
      ⟨265, 267, 32, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od4_80 :
    m9t10_01_odBoxOk 4
      ⟨267, 269, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od4_81 :
    m9t10_01_odBoxOk 4
      ⟨269, 271, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od4_82 :
    m9t10_01_odBoxOk 4
      ⟨271, 273, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od4_83 :
    m9t10_01_odBoxOk 4
      ⟨273, 275, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od4_84 :
    m9t10_01_odBoxOk 4
      ⟨275, 277, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od4_85 :
    m9t10_01_odBoxOk 4
      ⟨277, 279, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od4_86 :
    m9t10_01_odBoxOk 4
      ⟨279, 281, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od4_87 :
    m9t10_01_odBoxOk 4
      ⟨281, 283, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od4_88 :
    m9t10_01_odBoxOk 4
      ⟨283, 285, 32, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od4_89 :
    m9t10_01_odBoxOk 4
      ⟨285, 287, 32, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od4_90 :
    m9t10_01_odBoxOk 4
      ⟨287, 289, 32, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od4_91 :
    m9t10_01_odBoxOk 4
      ⟨289, 291, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od4_92 :
    m9t10_01_odBoxOk 4
      ⟨291, 293, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od4_93 :
    m9t10_01_odBoxOk 4
      ⟨293, 295, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od4_94 :
    m9t10_01_odBoxOk 4
      ⟨295, 297, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od4_95 :
    m9t10_01_odBoxOk 4
      ⟨297, 299, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od4_96 :
    m9t10_01_odBoxOk 4
      ⟨299, 301, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od4_97 :
    m9t10_01_odBoxOk 4
      ⟨301, 305, 32, 39, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od4_98 :
    m9t10_01_odBoxOk 4
      ⟨305, 309, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od4_99 :
    m9t10_01_odBoxOk 4
      ⟨309, 313, 32, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od4_100 :
    m9t10_01_odBoxOk 4
      ⟨313, 317, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od4_101 :
    m9t10_01_odBoxOk 4
      ⟨317, 321, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od4_102 :
    m9t10_01_odBoxOk 4
      ⟨321, 325, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od4_103 :
    m9t10_01_odBoxOk 4
      ⟨325, 329, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od4_104 :
    m9t10_01_odBoxOk 4
      ⟨329, 333, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od4_105 :
    m9t10_01_odBoxOk 4
      ⟨333, 337, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od4_106 :
    m9t10_01_odBoxOk 4
      ⟨337, 341, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od4_107 :
    m9t10_01_odBoxOk 4
      ⟨341, 345, 32, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od4_108 :
    m9t10_01_odBoxOk 4
      ⟨345, 349, 32, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od4_109 :
    m9t10_01_odBoxOk 4
      ⟨349, 353, 32, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od4_110 :
    m9t10_01_odBoxOk 4
      ⟨353, 361, 32, 37, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od4_111 :
    m9t10_01_odBoxOk 4
      ⟨361, 369, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od4_112 :
    m9t10_01_odBoxOk 4
      ⟨369, 377, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od4_113 :
    m9t10_01_odBoxOk 4
      ⟨377, 385, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od4_114 :
    m9t10_01_odBoxOk 4
      ⟨385, 393, 32, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od4_115 :
    m9t10_01_odBoxOk 4
      ⟨393, 401, 32, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od4_116 :
    m9t10_01_odBoxOk 4
      ⟨401, 409, 32, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od4_117 :
    m9t10_01_odBoxOk 4
      ⟨409, 417, 32, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od4_118 :
    m9t10_01_odBoxOk 4
      ⟨417, 425, 32, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od4_119 :
    m9t10_01_odBoxOk 4
      ⟨425, 433, 32, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od4_120 :
    m9t10_01_odBoxOk 4
      ⟨433, 441, 32, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od4_121 :
    m9t10_01_odBoxOk 4
      ⟨441, 449, 32, 35, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od4_122 :
    m9t10_01_odBoxOk 4
      ⟨449, 457, 32, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od4_123 :
    m9t10_01_odBoxOk 4
      ⟨457, 473, 32, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od4_124 :
    m9t10_01_odBoxOk 4
      ⟨473, 489, 32, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od4_125 :
    m9t10_01_odBoxOk 4
      ⟨489, 505, 32, 33, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od4_126 :
    m9t10_01_odBoxOk 4
      ⟨505, 521, 32, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od4_127 :
    m9t10_01_odBoxOk 4
      ⟨521, 537, 32, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od4_128 :
    m9t10_01_odBoxOk 4
      ⟨537, 553, 32, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od4_129 :
    m9t10_01_odBoxOk 4
      ⟨553, 569, 32, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od4_130 :
    m9t10_01_odBoxOk 4
      ⟨569, 585, 32, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od4_131 :
    m9t10_01_odBoxOk 4
      ⟨585, 601, 32, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od4_132 :
    m9t10_01_odBoxOk 4
      ⟨601, 617, 32, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od4_133 :
    m9t10_01_odBoxOk 4
      ⟨617, 633, 32, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od4_134 :
    m9t10_01_odBoxOk 4
      ⟨633, 649, 32, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od4_135 :
    m9t10_01_odBoxOk 4
      ⟨649, 681, 32, 28, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od4_136 :
    m9t10_01_odBoxOk 4
      ⟨681, 713, 32, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od4_137 :
    m9t10_01_odBoxOk 4
      ⟨713, 745, 32, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od4_138 :
    m9t10_01_odBoxOk 4
      ⟨745, 777, 32, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od4_139 :
    m9t10_01_odBoxOk 4
      ⟨777, 809, 32, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od4_140 :
    m9t10_01_odBoxOk 4
      ⟨809, 841, 32, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od4_141 :
    m9t10_01_odBoxOk 4
      ⟨841, 873, 32, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od4_142 :
    m9t10_01_odBoxOk 4
      ⟨873, 905, 32, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od4_143 :
    m9t10_01_odBoxOk 4
      ⟨905, 937, 32, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od4_144 :
    m9t10_01_odBoxOk 4
      ⟨937, 969, 32, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od4_145 :
    m9t10_01_odBoxOk 4
      ⟨969, 1001, 32, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od4_146 :
    m9t10_01_odBoxOk 4
      ⟨1001, 1033, 32, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od4_147 :
    m9t10_01_odBoxOk 4
      ⟨1033, 1097, 32, 16, 9, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od4_148 :
    m9t10_01_odBoxOk 4
      ⟨1097, 1161, 32, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od4_149 :
    m9t10_01_odBoxOk 4
      ⟨1161, 1225, 32, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od4_150 :
    m9t10_01_odBoxOk 4
      ⟨1225, 1289, 32, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od4_151 :
    m9t10_01_odBoxOk 4
      ⟨1289, 1353, 32, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od4_152 :
    m9t10_01_odBoxOk 4
      ⟨1353, 1417, 32, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od4_153 :
    m9t10_01_odBoxOk 4
      ⟨2834, 2953, 64, 4, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od4_154 :
    m9t10_01_odBoxOk 4
      ⟨2953, 3072, 64, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od4_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t10_01_pPos m9t10_01_pNeg m9t10_01_pPosCol m9t10_01_pNegCol
      1030 1032 2805 2806 2000 4
      48 1
      227 32 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t10_01_pPos m9t10_01_pNeg m9t10_01_pPosCol m9t10_01_pNegCol
      1030 1032 2805 2806 2000 4
      48 1
      5 1 (m9t10_01_od4_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od4_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od4_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od4_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od4_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od4_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od4_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od4_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od4_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od4_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od4_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od4_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od4_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od4_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od4_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od4_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od4_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od4_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od4_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od4_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od4_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od4_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od4_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od4_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od4_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od4_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od4_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od4_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od4_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od4_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od4_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od4_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od4_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od4_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od4_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od4_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od4_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od4_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od4_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od4_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od4_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od4_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od4_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od4_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od4_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od4_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od4_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od4_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od4_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od4_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od4_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od4_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od4_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od4_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od4_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od4_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od4_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od4_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od4_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od4_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od4_59 <|
  hr
private theorem m9t10_01_od4_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t10_01_pPos m9t10_01_pNeg m9t10_01_pPosCol m9t10_01_pNegCol
      1030 1032 2805 2806 2000 4
      48 1
      433 32 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t10_01_pPos m9t10_01_pNeg m9t10_01_pPosCol m9t10_01_pNegCol
      1030 1032 2805 2806 2000 4
      48 1
      227 32 (m9t10_01_od4_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od4_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od4_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od4_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od4_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od4_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od4_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od4_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od4_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od4_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od4_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od4_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od4_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od4_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od4_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od4_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od4_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od4_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od4_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od4_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od4_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od4_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od4_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od4_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od4_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od4_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od4_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od4_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od4_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od4_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od4_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od4_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od4_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od4_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od4_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od4_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od4_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od4_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od4_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od4_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od4_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od4_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od4_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od4_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od4_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od4_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od4_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od4_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od4_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od4_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od4_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od4_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od4_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od4_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od4_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od4_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od4_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od4_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od4_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od4_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od4_119 <|
  hr
private theorem m9t10_01_od4_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t10_01_pPos m9t10_01_pNeg m9t10_01_pPosCol m9t10_01_pNegCol
      1030 1032 2805 2806 2000 4
      48 1
      433 32 m9t10_01_od4_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od4_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od4_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od4_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od4_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od4_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od4_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od4_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od4_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od4_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od4_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od4_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od4_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od4_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od4_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od4_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od4_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od4_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od4_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od4_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od4_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od4_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od4_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od4_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od4_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od4_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od4_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od4_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od4_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od4_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od4_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od4_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od4_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od4_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od4_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od4_154 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m9t10_01_od4_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t10_01_pPos m9t10_01_pNeg m9t10_01_pPosCol m9t10_01_pNegCol
      1030 1032 2805 2806 2000 4
      48 1
      5 1 m9t10_01_od4_boxes = true :=
  m9t10_01_od4_ok_s0 <|
  m9t10_01_od4_ok_s1 <|
  m9t10_01_od4_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
