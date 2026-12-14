/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6SH07bbbaCore

/-!
# Mixed Odd Chunk 4 for `[0.517613,0.517656]x[1.397875,1.398]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [4..4]` for `b6sh_07bbba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b6sh_07bbba_od4_0 :
    b6sh_07bbba_odBoxOk 4
      ⟨80, 81, 16, 43, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od4_1 :
    b6sh_07bbba_odBoxOk 4
      ⟨81, 82, 16, 43, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od4_2 :
    b6sh_07bbba_odBoxOk 4
      ⟨82, 83, 16, 43, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od4_3 :
    b6sh_07bbba_odBoxOk 4
      ⟨83, 84, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od4_4 :
    b6sh_07bbba_odBoxOk 4
      ⟨84, 85, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od4_5 :
    b6sh_07bbba_odBoxOk 4
      ⟨85, 86, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od4_6 :
    b6sh_07bbba_odBoxOk 4
      ⟨86, 87, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od4_7 :
    b6sh_07bbba_odBoxOk 4
      ⟨87, 88, 16, 43, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od4_8 :
    b6sh_07bbba_odBoxOk 4
      ⟨88, 89, 16, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od4_9 :
    b6sh_07bbba_odBoxOk 4
      ⟨89, 90, 16, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od4_10 :
    b6sh_07bbba_odBoxOk 4
      ⟨90, 91, 16, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od4_11 :
    b6sh_07bbba_odBoxOk 4
      ⟨91, 92, 16, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od4_12 :
    b6sh_07bbba_odBoxOk 4
      ⟨184, 185, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od4_13 :
    b6sh_07bbba_odBoxOk 4
      ⟨185, 186, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od4_14 :
    b6sh_07bbba_odBoxOk 4
      ⟨186, 187, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od4_15 :
    b6sh_07bbba_odBoxOk 4
      ⟨187, 188, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od4_16 :
    b6sh_07bbba_odBoxOk 4
      ⟨188, 189, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od4_17 :
    b6sh_07bbba_odBoxOk 4
      ⟨189, 190, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od4_18 :
    b6sh_07bbba_odBoxOk 4
      ⟨190, 191, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od4_19 :
    b6sh_07bbba_odBoxOk 4
      ⟨191, 192, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od4_20 :
    b6sh_07bbba_odBoxOk 4
      ⟨384, 385, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od4_21 :
    b6sh_07bbba_odBoxOk 4
      ⟨385, 386, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od4_22 :
    b6sh_07bbba_odBoxOk 4
      ⟨386, 387, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od4_23 :
    b6sh_07bbba_odBoxOk 4
      ⟨387, 388, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od4_24 :
    b6sh_07bbba_odBoxOk 4
      ⟨388, 389, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od4_25 :
    b6sh_07bbba_odBoxOk 4
      ⟨778, 779, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od4_26 :
    b6sh_07bbba_odBoxOk 4
      ⟨779, 780, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od4_27 :
    b6sh_07bbba_odBoxOk 4
      ⟨780, 781, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od4_28 :
    b6sh_07bbba_odBoxOk 4
      ⟨781, 782, 128, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od4_29 :
    b6sh_07bbba_odBoxOk 4
      ⟨1564, 1565, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od4_30 :
    b6sh_07bbba_odBoxOk 4
      ⟨1565, 1566, 256, 48, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od4_31 :
    b6sh_07bbba_odBoxOk 4
      ⟨1566, 1567, 256, 48, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od4_32 :
    b6sh_07bbba_odBoxOk 4
      ⟨1567, 1568, 256, 48, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od4_33 :
    b6sh_07bbba_odBoxOk 4
      ⟨1568, 1569, 256, 48, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od4_34 :
    b6sh_07bbba_odBoxOk 4
      ⟨1569, 1570, 256, 48, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od4_35 :
    b6sh_07bbba_odBoxOk 4
      ⟨785, 786, 128, 42, 17, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od4_36 :
    b6sh_07bbba_odBoxOk 4
      ⟨786, 787, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od4_37 :
    b6sh_07bbba_odBoxOk 4
      ⟨787, 788, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od4_38 :
    b6sh_07bbba_odBoxOk 4
      ⟨394, 395, 64, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od4_39 :
    b6sh_07bbba_odBoxOk 4
      ⟨395, 396, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od4_40 :
    b6sh_07bbba_odBoxOk 4
      ⟨396, 397, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od4_41 :
    b6sh_07bbba_odBoxOk 4
      ⟨397, 398, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od4_42 :
    b6sh_07bbba_odBoxOk 4
      ⟨199, 200, 32, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od4_43 :
    b6sh_07bbba_odBoxOk 4
      ⟨200, 201, 32, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od4_44 :
    b6sh_07bbba_odBoxOk 4
      ⟨201, 202, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od4_45 :
    b6sh_07bbba_odBoxOk 4
      ⟨202, 203, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od4_46 :
    b6sh_07bbba_odBoxOk 4
      ⟨203, 204, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od4_47 :
    b6sh_07bbba_odBoxOk 4
      ⟨204, 205, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od4_48 :
    b6sh_07bbba_odBoxOk 4
      ⟨205, 207, 32, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od4_49 :
    b6sh_07bbba_odBoxOk 4
      ⟨207, 209, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od4_50 :
    b6sh_07bbba_odBoxOk 4
      ⟨209, 211, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od4_51 :
    b6sh_07bbba_odBoxOk 4
      ⟨211, 213, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od4_52 :
    b6sh_07bbba_odBoxOk 4
      ⟨213, 215, 32, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od4_53 :
    b6sh_07bbba_odBoxOk 4
      ⟨215, 217, 32, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od4_54 :
    b6sh_07bbba_odBoxOk 4
      ⟨217, 219, 32, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od4_55 :
    b6sh_07bbba_odBoxOk 4
      ⟨219, 221, 32, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od4_56 :
    b6sh_07bbba_odBoxOk 4
      ⟨221, 223, 32, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od4_57 :
    b6sh_07bbba_odBoxOk 4
      ⟨223, 227, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od4_58 :
    b6sh_07bbba_odBoxOk 4
      ⟨227, 231, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od4_59 :
    b6sh_07bbba_odBoxOk 4
      ⟨231, 235, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od4_60 :
    b6sh_07bbba_odBoxOk 4
      ⟨235, 239, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od4_61 :
    b6sh_07bbba_odBoxOk 4
      ⟨239, 243, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od4_62 :
    b6sh_07bbba_odBoxOk 4
      ⟨243, 247, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od4_63 :
    b6sh_07bbba_odBoxOk 4
      ⟨247, 251, 32, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od4_64 :
    b6sh_07bbba_odBoxOk 4
      ⟨251, 255, 32, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od4_65 :
    b6sh_07bbba_odBoxOk 4
      ⟨255, 259, 32, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od4_66 :
    b6sh_07bbba_odBoxOk 4
      ⟨259, 263, 32, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od4_67 :
    b6sh_07bbba_odBoxOk 4
      ⟨263, 267, 32, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od4_68 :
    b6sh_07bbba_odBoxOk 4
      ⟨267, 271, 32, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od4_69 :
    b6sh_07bbba_odBoxOk 4
      ⟨271, 275, 32, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od4_70 :
    b6sh_07bbba_odBoxOk 4
      ⟨275, 279, 32, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od4_71 :
    b6sh_07bbba_odBoxOk 4
      ⟨279, 283, 32, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od4_72 :
    b6sh_07bbba_odBoxOk 4
      ⟨283, 287, 32, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od4_73 :
    b6sh_07bbba_odBoxOk 4
      ⟨287, 291, 32, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od4_74 :
    b6sh_07bbba_odBoxOk 4
      ⟨291, 295, 32, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od4_75 :
    b6sh_07bbba_odBoxOk 4
      ⟨295, 299, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od4_76 :
    b6sh_07bbba_odBoxOk 4
      ⟨299, 303, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od4_77 :
    b6sh_07bbba_odBoxOk 4
      ⟨303, 307, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od4_78 :
    b6sh_07bbba_odBoxOk 4
      ⟨307, 311, 32, 39, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od4_79 :
    b6sh_07bbba_odBoxOk 4
      ⟨311, 313, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od4_80 :
    b6sh_07bbba_odBoxOk 4
      ⟨313, 315, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od4_81 :
    b6sh_07bbba_odBoxOk 4
      ⟨315, 317, 32, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od4_82 :
    b6sh_07bbba_odBoxOk 4
      ⟨317, 319, 32, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od4_83 :
    b6sh_07bbba_odBoxOk 4
      ⟨319, 321, 32, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od4_84 :
    b6sh_07bbba_odBoxOk 4
      ⟨321, 323, 32, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od4_85 :
    b6sh_07bbba_odBoxOk 4
      ⟨323, 325, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od4_86 :
    b6sh_07bbba_odBoxOk 4
      ⟨325, 327, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od4_87 :
    b6sh_07bbba_odBoxOk 4
      ⟨327, 329, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od4_88 :
    b6sh_07bbba_odBoxOk 4
      ⟨329, 331, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od4_89 :
    b6sh_07bbba_odBoxOk 4
      ⟨331, 333, 32, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od4_90 :
    b6sh_07bbba_odBoxOk 4
      ⟨333, 334, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od4_91 :
    b6sh_07bbba_odBoxOk 4
      ⟨334, 335, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od4_92 :
    b6sh_07bbba_odBoxOk 4
      ⟨335, 336, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od4_93 :
    b6sh_07bbba_odBoxOk 4
      ⟨336, 337, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od4_94 :
    b6sh_07bbba_odBoxOk 4
      ⟨337, 338, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od4_95 :
    b6sh_07bbba_odBoxOk 4
      ⟨338, 339, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od4_96 :
    b6sh_07bbba_odBoxOk 4
      ⟨339, 340, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od4_97 :
    b6sh_07bbba_odBoxOk 4
      ⟨340, 341, 32, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od4_98 :
    b6sh_07bbba_odBoxOk 4
      ⟨341, 342, 32, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od4_99 :
    b6sh_07bbba_odBoxOk 4
      ⟨342, 343, 32, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od4_100 :
    b6sh_07bbba_odBoxOk 4
      ⟨343, 344, 32, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od4_101 :
    b6sh_07bbba_odBoxOk 4
      ⟨344, 345, 32, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od4_102 :
    b6sh_07bbba_odBoxOk 4
      ⟨345, 346, 32, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od4_103 :
    b6sh_07bbba_odBoxOk 4
      ⟨346, 347, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od4_104 :
    b6sh_07bbba_odBoxOk 4
      ⟨347, 348, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od4_105 :
    b6sh_07bbba_odBoxOk 4
      ⟨348, 349, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od4_106 :
    b6sh_07bbba_odBoxOk 4
      ⟨349, 350, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od4_107 :
    b6sh_07bbba_odBoxOk 4
      ⟨350, 351, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od4_108 :
    b6sh_07bbba_odBoxOk 4
      ⟨351, 352, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od4_109 :
    b6sh_07bbba_odBoxOk 4
      ⟨352, 353, 32, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od4_110 :
    b6sh_07bbba_odBoxOk 4
      ⟨353, 355, 32, 37, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od4_111 :
    b6sh_07bbba_odBoxOk 4
      ⟨355, 357, 32, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od4_112 :
    b6sh_07bbba_odBoxOk 4
      ⟨357, 359, 32, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od4_113 :
    b6sh_07bbba_odBoxOk 4
      ⟨359, 361, 32, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od4_114 :
    b6sh_07bbba_odBoxOk 4
      ⟨361, 363, 32, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od4_115 :
    b6sh_07bbba_odBoxOk 4
      ⟨363, 365, 32, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od4_116 :
    b6sh_07bbba_odBoxOk 4
      ⟨365, 367, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od4_117 :
    b6sh_07bbba_odBoxOk 4
      ⟨367, 369, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od4_118 :
    b6sh_07bbba_odBoxOk 4
      ⟨369, 371, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od4_119 :
    b6sh_07bbba_odBoxOk 4
      ⟨371, 375, 32, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od4_120 :
    b6sh_07bbba_odBoxOk 4
      ⟨375, 379, 32, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od4_121 :
    b6sh_07bbba_odBoxOk 4
      ⟨379, 383, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od4_122 :
    b6sh_07bbba_odBoxOk 4
      ⟨383, 387, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od4_123 :
    b6sh_07bbba_odBoxOk 4
      ⟨387, 391, 32, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od4_124 :
    b6sh_07bbba_odBoxOk 4
      ⟨391, 395, 32, 36, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od4_125 :
    b6sh_07bbba_odBoxOk 4
      ⟨395, 399, 32, 36, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od4_126 :
    b6sh_07bbba_odBoxOk 4
      ⟨399, 403, 32, 36, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od4_127 :
    b6sh_07bbba_odBoxOk 4
      ⟨403, 407, 32, 36, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od4_128 :
    b6sh_07bbba_odBoxOk 4
      ⟨407, 411, 32, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od4_129 :
    b6sh_07bbba_odBoxOk 4
      ⟨411, 415, 32, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od4_130 :
    b6sh_07bbba_odBoxOk 4
      ⟨415, 423, 32, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od4_131 :
    b6sh_07bbba_odBoxOk 4
      ⟨423, 431, 32, 35, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od4_132 :
    b6sh_07bbba_odBoxOk 4
      ⟨431, 439, 32, 35, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od4_133 :
    b6sh_07bbba_odBoxOk 4
      ⟨439, 447, 32, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od4_134 :
    b6sh_07bbba_odBoxOk 4
      ⟨447, 455, 32, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od4_135 :
    b6sh_07bbba_odBoxOk 4
      ⟨455, 463, 32, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od4_136 :
    b6sh_07bbba_odBoxOk 4
      ⟨463, 471, 32, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od4_137 :
    b6sh_07bbba_odBoxOk 4
      ⟨471, 479, 32, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od4_138 :
    b6sh_07bbba_odBoxOk 4
      ⟨479, 487, 32, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od4_139 :
    b6sh_07bbba_odBoxOk 4
      ⟨487, 495, 32, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od4_140 :
    b6sh_07bbba_odBoxOk 4
      ⟨495, 503, 32, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od4_141 :
    b6sh_07bbba_odBoxOk 4
      ⟨503, 511, 32, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od4_142 :
    b6sh_07bbba_odBoxOk 4
      ⟨511, 519, 32, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od4_143 :
    b6sh_07bbba_odBoxOk 4
      ⟨519, 535, 32, 32, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od4_144 :
    b6sh_07bbba_odBoxOk 4
      ⟨535, 551, 32, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od4_145 :
    b6sh_07bbba_odBoxOk 4
      ⟨551, 567, 32, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od4_146 :
    b6sh_07bbba_odBoxOk 4
      ⟨567, 583, 32, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od4_147 :
    b6sh_07bbba_odBoxOk 4
      ⟨583, 599, 32, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od4_148 :
    b6sh_07bbba_odBoxOk 4
      ⟨599, 615, 32, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od4_149 :
    b6sh_07bbba_odBoxOk 4
      ⟨615, 631, 32, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od4_150 :
    b6sh_07bbba_odBoxOk 4
      ⟨631, 647, 32, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od4_151 :
    b6sh_07bbba_odBoxOk 4
      ⟨647, 663, 32, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od4_152 :
    b6sh_07bbba_odBoxOk 4
      ⟨663, 679, 32, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od4_153 :
    b6sh_07bbba_odBoxOk 4
      ⟨679, 695, 32, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od4_154 :
    b6sh_07bbba_odBoxOk 4
      ⟨695, 711, 32, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od4_155 :
    b6sh_07bbba_odBoxOk 4
      ⟨711, 727, 32, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od4_156 :
    b6sh_07bbba_odBoxOk 4
      ⟨727, 743, 32, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od4_157 :
    b6sh_07bbba_odBoxOk 4
      ⟨743, 775, 32, 25, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od4_158 :
    b6sh_07bbba_odBoxOk 4
      ⟨775, 807, 32, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od4_159 :
    b6sh_07bbba_odBoxOk 4
      ⟨807, 839, 32, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od4_160 :
    b6sh_07bbba_odBoxOk 4
      ⟨839, 871, 32, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od4_161 :
    b6sh_07bbba_odBoxOk 4
      ⟨871, 903, 32, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od4_162 :
    b6sh_07bbba_odBoxOk 4
      ⟨903, 935, 32, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od4_163 :
    b6sh_07bbba_odBoxOk 4
      ⟨935, 967, 32, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od4_164 :
    b6sh_07bbba_odBoxOk 4
      ⟨967, 999, 32, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od4_165 :
    b6sh_07bbba_odBoxOk 4
      ⟨999, 1031, 32, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od4_166 :
    b6sh_07bbba_odBoxOk 4
      ⟨1031, 1063, 32, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od4_167 :
    b6sh_07bbba_odBoxOk 4
      ⟨1063, 1095, 32, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od4_168 :
    b6sh_07bbba_odBoxOk 4
      ⟨1095, 1127, 32, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od4_169 :
    b6sh_07bbba_odBoxOk 4
      ⟨1127, 1159, 32, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od4_170 :
    b6sh_07bbba_odBoxOk 4
      ⟨1159, 1191, 32, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od4_171 :
    b6sh_07bbba_odBoxOk 4
      ⟨1191, 1223, 32, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od4_172 :
    b6sh_07bbba_odBoxOk 4
      ⟨1223, 1255, 32, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od4_173 :
    b6sh_07bbba_odBoxOk 4
      ⟨1255, 1319, 32, 9, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od4_174 :
    b6sh_07bbba_odBoxOk 4
      ⟨1319, 1383, 32, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od4_175 :
    b6sh_07bbba_odBoxOk 4
      ⟨1383, 1447, 32, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od4_176 :
    b6sh_07bbba_odBoxOk 4
      ⟨2894, 2983, 64, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od4_177 :
    b6sh_07bbba_odBoxOk 4
      ⟨2983, 3072, 64, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od4_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6sh_07bbba_pPos b6sh_07bbba_pNeg b6sh_07bbba_pPosCol b6sh_07bbba_pNegCol
      82818 82825 223660 223680 160000 4
      48 1
      235 32 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6sh_07bbba_pPos b6sh_07bbba_pNeg b6sh_07bbba_pPosCol b6sh_07bbba_pNegCol
      82818 82825 223660 223680 160000 4
      48 1
      5 1 (b6sh_07bbba_od4_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od4_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od4_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od4_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od4_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od4_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od4_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od4_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od4_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od4_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od4_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od4_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od4_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od4_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od4_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od4_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od4_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od4_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od4_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od4_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od4_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od4_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od4_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od4_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od4_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od4_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od4_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od4_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od4_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od4_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od4_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od4_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od4_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od4_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od4_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od4_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od4_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od4_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od4_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od4_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od4_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od4_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od4_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od4_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od4_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od4_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od4_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od4_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od4_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od4_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od4_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od4_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od4_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od4_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od4_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od4_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od4_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od4_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od4_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od4_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od4_59 <|
  hr
private theorem b6sh_07bbba_od4_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6sh_07bbba_pPos b6sh_07bbba_pNeg b6sh_07bbba_pPosCol b6sh_07bbba_pNegCol
      82818 82825 223660 223680 160000 4
      48 1
      375 32 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6sh_07bbba_pPos b6sh_07bbba_pNeg b6sh_07bbba_pPosCol b6sh_07bbba_pNegCol
      82818 82825 223660 223680 160000 4
      48 1
      235 32 (b6sh_07bbba_od4_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od4_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od4_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od4_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od4_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od4_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od4_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od4_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od4_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od4_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od4_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od4_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od4_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od4_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od4_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od4_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od4_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od4_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od4_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od4_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od4_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od4_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od4_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od4_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od4_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od4_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od4_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od4_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od4_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od4_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od4_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od4_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od4_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od4_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od4_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od4_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od4_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od4_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od4_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od4_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od4_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od4_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od4_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od4_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od4_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od4_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od4_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od4_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od4_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od4_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od4_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od4_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od4_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od4_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od4_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od4_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od4_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od4_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od4_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od4_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od4_119 <|
  hr
private theorem b6sh_07bbba_od4_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6sh_07bbba_pPos b6sh_07bbba_pNeg b6sh_07bbba_pPosCol b6sh_07bbba_pNegCol
      82818 82825 223660 223680 160000 4
      48 1
      375 32 b6sh_07bbba_od4_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od4_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od4_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od4_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od4_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od4_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od4_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od4_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od4_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od4_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od4_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od4_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od4_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od4_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od4_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od4_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od4_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od4_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od4_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od4_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od4_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od4_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od4_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od4_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od4_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od4_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od4_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od4_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od4_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od4_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od4_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od4_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od4_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od4_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od4_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od4_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od4_155 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od4_156 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od4_157 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od4_158 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od4_159 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od4_160 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od4_161 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od4_162 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od4_163 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od4_164 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od4_165 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od4_166 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od4_167 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od4_168 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od4_169 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od4_170 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od4_171 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od4_172 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od4_173 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od4_174 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od4_175 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od4_176 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od4_177 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem b6sh_07bbba_od4_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6sh_07bbba_pPos b6sh_07bbba_pNeg b6sh_07bbba_pPosCol b6sh_07bbba_pNegCol
      82818 82825 223660 223680 160000 4
      48 1
      5 1 b6sh_07bbba_od4_boxes = true :=
  b6sh_07bbba_od4_ok_s0 <|
  b6sh_07bbba_od4_ok_s1 <|
  b6sh_07bbba_od4_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
