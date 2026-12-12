/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T0803aCore

/-!
# Mixed Odd Chunk 4 for `[0.515,0.5155]x[1.3995,1.4]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [4..4]` for `m9t08_03a` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9t08_03a_od4_0 :
    m9t08_03a_odBoxOk 4
      ⟨80, 81, 16, 55, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od4_1 :
    m9t08_03a_odBoxOk 4
      ⟨81, 82, 16, 55, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od4_2 :
    m9t08_03a_odBoxOk 4
      ⟨82, 83, 16, 55, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od4_3 :
    m9t08_03a_odBoxOk 4
      ⟨83, 84, 16, 55, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od4_4 :
    m9t08_03a_odBoxOk 4
      ⟨84, 85, 16, 55, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od4_5 :
    m9t08_03a_odBoxOk 4
      ⟨85, 86, 16, 55, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od4_6 :
    m9t08_03a_odBoxOk 4
      ⟨86, 87, 16, 55, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od4_7 :
    m9t08_03a_odBoxOk 4
      ⟨87, 88, 16, 55, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od4_8 :
    m9t08_03a_odBoxOk 4
      ⟨176, 177, 32, 55, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od4_9 :
    m9t08_03a_odBoxOk 4
      ⟨177, 178, 32, 55, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od4_10 :
    m9t08_03a_odBoxOk 4
      ⟨178, 179, 32, 55, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od4_11 :
    m9t08_03a_odBoxOk 4
      ⟨179, 180, 32, 55, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od4_12 :
    m9t08_03a_odBoxOk 4
      ⟨180, 181, 32, 55, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od4_13 :
    m9t08_03a_odBoxOk 4
      ⟨181, 182, 32, 55, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od4_14 :
    m9t08_03a_odBoxOk 4
      ⟨182, 183, 32, 55, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od4_15 :
    m9t08_03a_odBoxOk 4
      ⟨183, 184, 32, 55, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od4_16 :
    m9t08_03a_odBoxOk 4
      ⟨184, 185, 32, 55, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od4_17 :
    m9t08_03a_odBoxOk 4
      ⟨185, 186, 32, 55, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od4_18 :
    m9t08_03a_odBoxOk 4
      ⟨186, 187, 32, 55, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od4_19 :
    m9t08_03a_odBoxOk 4
      ⟨187, 188, 32, 55, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od4_20 :
    m9t08_03a_odBoxOk 4
      ⟨188, 189, 32, 55, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od4_21 :
    m9t08_03a_odBoxOk 4
      ⟨189, 190, 32, 55, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od4_22 :
    m9t08_03a_odBoxOk 4
      ⟨190, 191, 32, 55, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od4_23 :
    m9t08_03a_odBoxOk 4
      ⟨191, 192, 32, 55, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od4_24 :
    m9t08_03a_odBoxOk 4
      ⟨384, 385, 64, 54, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od4_25 :
    m9t08_03a_odBoxOk 4
      ⟨385, 386, 64, 54, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od4_26 :
    m9t08_03a_odBoxOk 4
      ⟨386, 387, 64, 54, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od4_27 :
    m9t08_03a_odBoxOk 4
      ⟨387, 388, 64, 54, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od4_28 :
    m9t08_03a_odBoxOk 4
      ⟨388, 389, 64, 54, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od4_29 :
    m9t08_03a_odBoxOk 4
      ⟨389, 390, 64, 54, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od4_30 :
    m9t08_03a_odBoxOk 4
      ⟨390, 391, 64, 54, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od4_31 :
    m9t08_03a_odBoxOk 4
      ⟨391, 392, 64, 54, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od4_32 :
    m9t08_03a_odBoxOk 4
      ⟨392, 393, 64, 54, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od4_33 :
    m9t08_03a_odBoxOk 4
      ⟨393, 394, 64, 54, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od4_34 :
    m9t08_03a_odBoxOk 4
      ⟨394, 395, 64, 54, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od4_35 :
    m9t08_03a_odBoxOk 4
      ⟨395, 396, 64, 54, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od4_36 :
    m9t08_03a_odBoxOk 4
      ⟨396, 397, 64, 54, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od4_37 :
    m9t08_03a_odBoxOk 4
      ⟨397, 398, 64, 54, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od4_38 :
    m9t08_03a_odBoxOk 4
      ⟨199, 200, 32, 54, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od4_39 :
    m9t08_03a_odBoxOk 4
      ⟨200, 201, 32, 54, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od4_40 :
    m9t08_03a_odBoxOk 4
      ⟨201, 202, 32, 54, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od4_41 :
    m9t08_03a_odBoxOk 4
      ⟨202, 203, 32, 54, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od4_42 :
    m9t08_03a_odBoxOk 4
      ⟨203, 204, 32, 54, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od4_43 :
    m9t08_03a_odBoxOk 4
      ⟨204, 205, 32, 54, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od4_44 :
    m9t08_03a_odBoxOk 4
      ⟨205, 206, 32, 54, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od4_45 :
    m9t08_03a_odBoxOk 4
      ⟨206, 207, 32, 54, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od4_46 :
    m9t08_03a_odBoxOk 4
      ⟨207, 209, 32, 54, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od4_47 :
    m9t08_03a_odBoxOk 4
      ⟨209, 211, 32, 54, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od4_48 :
    m9t08_03a_odBoxOk 4
      ⟨211, 213, 32, 54, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od4_49 :
    m9t08_03a_odBoxOk 4
      ⟨213, 215, 32, 54, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od4_50 :
    m9t08_03a_odBoxOk 4
      ⟨215, 217, 32, 54, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od4_51 :
    m9t08_03a_odBoxOk 4
      ⟨217, 219, 32, 54, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od4_52 :
    m9t08_03a_odBoxOk 4
      ⟨219, 221, 32, 54, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od4_53 :
    m9t08_03a_odBoxOk 4
      ⟨221, 223, 32, 54, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od4_54 :
    m9t08_03a_odBoxOk 4
      ⟨223, 225, 32, 54, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od4_55 :
    m9t08_03a_odBoxOk 4
      ⟨225, 227, 32, 53, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od4_56 :
    m9t08_03a_odBoxOk 4
      ⟨227, 229, 32, 53, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od4_57 :
    m9t08_03a_odBoxOk 4
      ⟨229, 231, 32, 53, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od4_58 :
    m9t08_03a_odBoxOk 4
      ⟨231, 233, 32, 53, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od4_59 :
    m9t08_03a_odBoxOk 4
      ⟨233, 235, 32, 53, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od4_60 :
    m9t08_03a_odBoxOk 4
      ⟨235, 237, 32, 53, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od4_61 :
    m9t08_03a_odBoxOk 4
      ⟨237, 239, 32, 53, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od4_62 :
    m9t08_03a_odBoxOk 4
      ⟨239, 243, 32, 53, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od4_63 :
    m9t08_03a_odBoxOk 4
      ⟨243, 247, 32, 53, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od4_64 :
    m9t08_03a_odBoxOk 4
      ⟨247, 251, 32, 53, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od4_65 :
    m9t08_03a_odBoxOk 4
      ⟨251, 255, 32, 53, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od4_66 :
    m9t08_03a_odBoxOk 4
      ⟨255, 259, 32, 53, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od4_67 :
    m9t08_03a_odBoxOk 4
      ⟨259, 263, 32, 52, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od4_68 :
    m9t08_03a_odBoxOk 4
      ⟨263, 267, 32, 52, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od4_69 :
    m9t08_03a_odBoxOk 4
      ⟨267, 271, 32, 52, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od4_70 :
    m9t08_03a_odBoxOk 4
      ⟨271, 275, 32, 52, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od4_71 :
    m9t08_03a_odBoxOk 4
      ⟨275, 279, 32, 52, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od4_72 :
    m9t08_03a_odBoxOk 4
      ⟨279, 281, 32, 52, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od4_73 :
    m9t08_03a_odBoxOk 4
      ⟨281, 283, 32, 52, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od4_74 :
    m9t08_03a_odBoxOk 4
      ⟨283, 285, 32, 52, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od4_75 :
    m9t08_03a_odBoxOk 4
      ⟨285, 287, 32, 52, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od4_76 :
    m9t08_03a_odBoxOk 4
      ⟨287, 289, 32, 52, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od4_77 :
    m9t08_03a_odBoxOk 4
      ⟨289, 291, 32, 51, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od4_78 :
    m9t08_03a_odBoxOk 4
      ⟨291, 293, 32, 51, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od4_79 :
    m9t08_03a_odBoxOk 4
      ⟨293, 295, 32, 51, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od4_80 :
    m9t08_03a_odBoxOk 4
      ⟨295, 297, 32, 51, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od4_81 :
    m9t08_03a_odBoxOk 4
      ⟨297, 299, 32, 51, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od4_82 :
    m9t08_03a_odBoxOk 4
      ⟨299, 301, 32, 51, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od4_83 :
    m9t08_03a_odBoxOk 4
      ⟨301, 303, 32, 51, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od4_84 :
    m9t08_03a_odBoxOk 4
      ⟨303, 305, 32, 51, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od4_85 :
    m9t08_03a_odBoxOk 4
      ⟨305, 307, 32, 51, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od4_86 :
    m9t08_03a_odBoxOk 4
      ⟨307, 309, 32, 51, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od4_87 :
    m9t08_03a_odBoxOk 4
      ⟨309, 311, 32, 51, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od4_88 :
    m9t08_03a_odBoxOk 4
      ⟨311, 313, 32, 51, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od4_89 :
    m9t08_03a_odBoxOk 4
      ⟨313, 315, 32, 51, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od4_90 :
    m9t08_03a_odBoxOk 4
      ⟨315, 316, 32, 51, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od4_91 :
    m9t08_03a_odBoxOk 4
      ⟨316, 317, 32, 51, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od4_92 :
    m9t08_03a_odBoxOk 4
      ⟨317, 318, 32, 51, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od4_93 :
    m9t08_03a_odBoxOk 4
      ⟨318, 319, 32, 51, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od4_94 :
    m9t08_03a_odBoxOk 4
      ⟨319, 320, 32, 51, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od4_95 :
    m9t08_03a_odBoxOk 4
      ⟨320, 321, 32, 50, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od4_96 :
    m9t08_03a_odBoxOk 4
      ⟨321, 322, 32, 50, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od4_97 :
    m9t08_03a_odBoxOk 4
      ⟨322, 323, 32, 50, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od4_98 :
    m9t08_03a_odBoxOk 4
      ⟨323, 324, 32, 50, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od4_99 :
    m9t08_03a_odBoxOk 4
      ⟨324, 325, 32, 50, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od4_100 :
    m9t08_03a_odBoxOk 4
      ⟨325, 326, 32, 50, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od4_101 :
    m9t08_03a_odBoxOk 4
      ⟨326, 327, 32, 50, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od4_102 :
    m9t08_03a_odBoxOk 4
      ⟨327, 328, 32, 50, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od4_103 :
    m9t08_03a_odBoxOk 4
      ⟨328, 329, 32, 50, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od4_104 :
    m9t08_03a_odBoxOk 4
      ⟨329, 330, 32, 50, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od4_105 :
    m9t08_03a_odBoxOk 4
      ⟨330, 331, 32, 50, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od4_106 :
    m9t08_03a_odBoxOk 4
      ⟨331, 332, 32, 50, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od4_107 :
    m9t08_03a_odBoxOk 4
      ⟨332, 333, 32, 50, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od4_108 :
    m9t08_03a_odBoxOk 4
      ⟨333, 334, 32, 50, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od4_109 :
    m9t08_03a_odBoxOk 4
      ⟨334, 335, 32, 50, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od4_110 :
    m9t08_03a_odBoxOk 4
      ⟨335, 336, 32, 50, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od4_111 :
    m9t08_03a_odBoxOk 4
      ⟨336, 337, 32, 50, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od4_112 :
    m9t08_03a_odBoxOk 4
      ⟨337, 338, 32, 50, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od4_113 :
    m9t08_03a_odBoxOk 4
      ⟨169, 170, 16, 50, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od4_114 :
    m9t08_03a_odBoxOk 4
      ⟨170, 171, 16, 50, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od4_115 :
    m9t08_03a_odBoxOk 4
      ⟨171, 172, 16, 50, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od4_116 :
    m9t08_03a_odBoxOk 4
      ⟨172, 173, 16, 50, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od4_117 :
    m9t08_03a_odBoxOk 4
      ⟨173, 174, 16, 50, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od4_118 :
    m9t08_03a_odBoxOk 4
      ⟨174, 175, 16, 50, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od4_119 :
    m9t08_03a_odBoxOk 4
      ⟨175, 176, 16, 50, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od4_120 :
    m9t08_03a_odBoxOk 4
      ⟨176, 177, 16, 49, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od4_121 :
    m9t08_03a_odBoxOk 4
      ⟨177, 178, 16, 49, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od4_122 :
    m9t08_03a_odBoxOk 4
      ⟨178, 179, 16, 49, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od4_123 :
    m9t08_03a_odBoxOk 4
      ⟨179, 181, 16, 49, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od4_124 :
    m9t08_03a_odBoxOk 4
      ⟨181, 183, 16, 49, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od4_125 :
    m9t08_03a_odBoxOk 4
      ⟨183, 185, 16, 49, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od4_126 :
    m9t08_03a_odBoxOk 4
      ⟨185, 187, 16, 49, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od4_127 :
    m9t08_03a_odBoxOk 4
      ⟨187, 189, 16, 49, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od4_128 :
    m9t08_03a_odBoxOk 4
      ⟨189, 191, 16, 49, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od4_129 :
    m9t08_03a_odBoxOk 4
      ⟨191, 193, 16, 49, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od4_130 :
    m9t08_03a_odBoxOk 4
      ⟨193, 195, 16, 48, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od4_131 :
    m9t08_03a_odBoxOk 4
      ⟨195, 197, 16, 48, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od4_132 :
    m9t08_03a_odBoxOk 4
      ⟨197, 199, 16, 48, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od4_133 :
    m9t08_03a_odBoxOk 4
      ⟨199, 201, 16, 48, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od4_134 :
    m9t08_03a_odBoxOk 4
      ⟨201, 203, 16, 48, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od4_135 :
    m9t08_03a_odBoxOk 4
      ⟨203, 207, 16, 48, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od4_136 :
    m9t08_03a_odBoxOk 4
      ⟨207, 211, 16, 48, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od4_137 :
    m9t08_03a_odBoxOk 4
      ⟨211, 215, 16, 47, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od4_138 :
    m9t08_03a_odBoxOk 4
      ⟨215, 219, 16, 47, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od4_139 :
    m9t08_03a_odBoxOk 4
      ⟨219, 223, 16, 47, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od4_140 :
    m9t08_03a_odBoxOk 4
      ⟨223, 227, 16, 47, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od4_141 :
    m9t08_03a_odBoxOk 4
      ⟨227, 231, 16, 46, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od4_142 :
    m9t08_03a_odBoxOk 4
      ⟨231, 235, 16, 46, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od4_143 :
    m9t08_03a_odBoxOk 4
      ⟨235, 239, 16, 46, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od4_144 :
    m9t08_03a_odBoxOk 4
      ⟨239, 243, 16, 46, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od4_145 :
    m9t08_03a_odBoxOk 4
      ⟨243, 247, 16, 45, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od4_146 :
    m9t08_03a_odBoxOk 4
      ⟨247, 251, 16, 45, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od4_147 :
    m9t08_03a_odBoxOk 4
      ⟨251, 255, 16, 45, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od4_148 :
    m9t08_03a_odBoxOk 4
      ⟨255, 259, 16, 45, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od4_149 :
    m9t08_03a_odBoxOk 4
      ⟨259, 267, 16, 44, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od4_150 :
    m9t08_03a_odBoxOk 4
      ⟨267, 275, 16, 44, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od4_151 :
    m9t08_03a_odBoxOk 4
      ⟨275, 283, 16, 43, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od4_152 :
    m9t08_03a_odBoxOk 4
      ⟨283, 291, 16, 43, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od4_153 :
    m9t08_03a_odBoxOk 4
      ⟨291, 299, 16, 42, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od4_154 :
    m9t08_03a_odBoxOk 4
      ⟨299, 307, 16, 42, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od4_155 :
    m9t08_03a_odBoxOk 4
      ⟨307, 315, 16, 41, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od4_156 :
    m9t08_03a_odBoxOk 4
      ⟨315, 323, 16, 41, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od4_157 :
    m9t08_03a_odBoxOk 4
      ⟨323, 331, 16, 40, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od4_158 :
    m9t08_03a_odBoxOk 4
      ⟨331, 339, 16, 40, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od4_159 :
    m9t08_03a_odBoxOk 4
      ⟨339, 347, 16, 39, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od4_160 :
    m9t08_03a_odBoxOk 4
      ⟨347, 355, 16, 39, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od4_161 :
    m9t08_03a_odBoxOk 4
      ⟨355, 363, 16, 38, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od4_162 :
    m9t08_03a_odBoxOk 4
      ⟨363, 371, 16, 38, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od4_163 :
    m9t08_03a_odBoxOk 4
      ⟨371, 379, 16, 37, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od4_164 :
    m9t08_03a_odBoxOk 4
      ⟨379, 387, 16, 37, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od4_165 :
    m9t08_03a_odBoxOk 4
      ⟨387, 403, 16, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od4_166 :
    m9t08_03a_odBoxOk 4
      ⟨403, 419, 16, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od4_167 :
    m9t08_03a_odBoxOk 4
      ⟨419, 435, 16, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od4_168 :
    m9t08_03a_odBoxOk 4
      ⟨435, 451, 16, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od4_169 :
    m9t08_03a_odBoxOk 4
      ⟨451, 467, 16, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od4_170 :
    m9t08_03a_odBoxOk 4
      ⟨467, 483, 16, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od4_171 :
    m9t08_03a_odBoxOk 4
      ⟨483, 499, 16, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od4_172 :
    m9t08_03a_odBoxOk 4
      ⟨499, 515, 16, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od4_173 :
    m9t08_03a_odBoxOk 4
      ⟨515, 531, 16, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od4_174 :
    m9t08_03a_odBoxOk 4
      ⟨531, 547, 16, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od4_175 :
    m9t08_03a_odBoxOk 4
      ⟨547, 563, 16, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od4_176 :
    m9t08_03a_odBoxOk 4
      ⟨563, 579, 16, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od4_177 :
    m9t08_03a_odBoxOk 4
      ⟨579, 595, 16, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od4_178 :
    m9t08_03a_odBoxOk 4
      ⟨595, 611, 16, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od4_179 :
    m9t08_03a_odBoxOk 4
      ⟨611, 627, 16, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od4_180 :
    m9t08_03a_odBoxOk 4
      ⟨627, 643, 16, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od4_181 :
    m9t08_03a_odBoxOk 4
      ⟨643, 659, 16, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od4_182 :
    m9t08_03a_odBoxOk 4
      ⟨659, 675, 16, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od4_183 :
    m9t08_03a_odBoxOk 4
      ⟨675, 707, 16, 18, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od4_184 :
    m9t08_03a_odBoxOk 4
      ⟨707, 739, 16, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od4_185 :
    m9t08_03a_odBoxOk 4
      ⟨739, 771, 16, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od4_186 :
    m9t08_03a_odBoxOk 4
      ⟨771, 803, 16, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od4_187 :
    m9t08_03a_odBoxOk 4
      ⟨803, 835, 16, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od4_188 :
    m9t08_03a_odBoxOk 4
      ⟨835, 867, 16, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od4_189 :
    m9t08_03a_odBoxOk 4
      ⟨867, 899, 16, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od4_190 :
    m9t08_03a_odBoxOk 4
      ⟨1798, 1859, 32, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od4_191 :
    m9t08_03a_odBoxOk 4
      ⟨1859, 1920, 32, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od4_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_03a_pPos m9t08_03a_pNeg m9t08_03a_pPosCol m9t08_03a_pNegCol
      1030 1031 2799 2800 2000 4
      60 1
      235 32 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_03a_pPos m9t08_03a_pNeg m9t08_03a_pPosCol m9t08_03a_pNegCol
      1030 1031 2799 2800 2000 4
      60 1
      5 1 (m9t08_03a_od4_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od4_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od4_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od4_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od4_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od4_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od4_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od4_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od4_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od4_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od4_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od4_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od4_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od4_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od4_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od4_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od4_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od4_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od4_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od4_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od4_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od4_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od4_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od4_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od4_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od4_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od4_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od4_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od4_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od4_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od4_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od4_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od4_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od4_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od4_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od4_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od4_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od4_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od4_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od4_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od4_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od4_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od4_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od4_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od4_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od4_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od4_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od4_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od4_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od4_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od4_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od4_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od4_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od4_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od4_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od4_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od4_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od4_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od4_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od4_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od4_59 <|
  hr
private theorem m9t08_03a_od4_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_03a_pPos m9t08_03a_pNeg m9t08_03a_pPosCol m9t08_03a_pNegCol
      1030 1031 2799 2800 2000 4
      60 1
      176 16 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_03a_pPos m9t08_03a_pNeg m9t08_03a_pPosCol m9t08_03a_pNegCol
      1030 1031 2799 2800 2000 4
      60 1
      235 32 (m9t08_03a_od4_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od4_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od4_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od4_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od4_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od4_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od4_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od4_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od4_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od4_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od4_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od4_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od4_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od4_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od4_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od4_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od4_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od4_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od4_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od4_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od4_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od4_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od4_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od4_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od4_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od4_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od4_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od4_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od4_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od4_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od4_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od4_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od4_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od4_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od4_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od4_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od4_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od4_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od4_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od4_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od4_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od4_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od4_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od4_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od4_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od4_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od4_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od4_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od4_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od4_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od4_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od4_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od4_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od4_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od4_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od4_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od4_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od4_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od4_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od4_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od4_119 <|
  hr
private theorem m9t08_03a_od4_ok_s2 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_03a_pPos m9t08_03a_pNeg m9t08_03a_pPosCol m9t08_03a_pNegCol
      1030 1031 2799 2800 2000 4
      60 1
      627 16 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_03a_pPos m9t08_03a_pNeg m9t08_03a_pPosCol m9t08_03a_pNegCol
      1030 1031 2799 2800 2000 4
      60 1
      176 16 (m9t08_03a_od4_boxes_c2 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od4_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od4_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od4_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od4_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od4_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od4_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od4_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od4_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od4_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od4_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od4_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od4_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od4_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od4_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od4_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od4_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od4_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od4_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od4_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od4_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od4_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od4_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od4_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od4_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od4_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od4_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od4_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od4_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od4_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od4_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od4_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od4_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od4_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od4_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od4_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od4_155 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od4_156 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od4_157 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od4_158 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od4_159 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od4_160 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od4_161 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od4_162 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od4_163 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od4_164 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od4_165 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od4_166 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od4_167 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od4_168 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od4_169 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od4_170 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od4_171 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od4_172 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od4_173 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od4_174 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od4_175 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od4_176 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od4_177 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od4_178 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od4_179 <|
  hr
private theorem m9t08_03a_od4_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_03a_pPos m9t08_03a_pNeg m9t08_03a_pPosCol m9t08_03a_pNegCol
      1030 1031 2799 2800 2000 4
      60 1
      627 16 m9t08_03a_od4_boxes_c3 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od4_180 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od4_181 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od4_182 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od4_183 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od4_184 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od4_185 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od4_186 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od4_187 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od4_188 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od4_189 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od4_190 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od4_191 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m9t08_03a_od4_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_03a_pPos m9t08_03a_pNeg m9t08_03a_pPosCol m9t08_03a_pNegCol
      1030 1031 2799 2800 2000 4
      60 1
      5 1 m9t08_03a_od4_boxes = true :=
  m9t08_03a_od4_ok_s0 <|
  m9t08_03a_od4_ok_s1 <|
  m9t08_03a_od4_ok_s2 <|
  m9t08_03a_od4_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
