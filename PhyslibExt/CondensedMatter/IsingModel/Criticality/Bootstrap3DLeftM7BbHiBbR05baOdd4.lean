/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7BbHiBbR05baCore

/-!
# Mixed Odd Chunk 4 for `[0.514625,0.515]x[1.375781,1.376484]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [4..4]` for `m7hbbr_05ba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m7hbbr_05ba_od4_0 :
    m7hbbr_05ba_odBoxOk 4
      ⟨40, 41, 8, 43, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od4_1 :
    m7hbbr_05ba_odBoxOk 4
      ⟨41, 42, 8, 43, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od4_2 :
    m7hbbr_05ba_odBoxOk 4
      ⟨84, 85, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od4_3 :
    m7hbbr_05ba_odBoxOk 4
      ⟨85, 86, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od4_4 :
    m7hbbr_05ba_odBoxOk 4
      ⟨86, 87, 16, 43, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od4_5 :
    m7hbbr_05ba_odBoxOk 4
      ⟨87, 88, 16, 43, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od4_6 :
    m7hbbr_05ba_odBoxOk 4
      ⟨176, 177, 32, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od4_7 :
    m7hbbr_05ba_odBoxOk 4
      ⟨177, 178, 32, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od4_8 :
    m7hbbr_05ba_odBoxOk 4
      ⟨178, 179, 32, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od4_9 :
    m7hbbr_05ba_odBoxOk 4
      ⟨179, 180, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od4_10 :
    m7hbbr_05ba_odBoxOk 4
      ⟨180, 181, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od4_11 :
    m7hbbr_05ba_odBoxOk 4
      ⟨181, 182, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od4_12 :
    m7hbbr_05ba_odBoxOk 4
      ⟨182, 183, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od4_13 :
    m7hbbr_05ba_odBoxOk 4
      ⟨183, 184, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od4_14 :
    m7hbbr_05ba_odBoxOk 4
      ⟨184, 185, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od4_15 :
    m7hbbr_05ba_odBoxOk 4
      ⟨185, 186, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od4_16 :
    m7hbbr_05ba_odBoxOk 4
      ⟨186, 187, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od4_17 :
    m7hbbr_05ba_odBoxOk 4
      ⟨187, 188, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od4_18 :
    m7hbbr_05ba_odBoxOk 4
      ⟨188, 189, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od4_19 :
    m7hbbr_05ba_odBoxOk 4
      ⟨189, 190, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od4_20 :
    m7hbbr_05ba_odBoxOk 4
      ⟨190, 191, 32, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od4_21 :
    m7hbbr_05ba_odBoxOk 4
      ⟨382, 383, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od4_22 :
    m7hbbr_05ba_odBoxOk 4
      ⟨383, 384, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od4_23 :
    m7hbbr_05ba_odBoxOk 4
      ⟨384, 385, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od4_24 :
    m7hbbr_05ba_odBoxOk 4
      ⟨385, 386, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od4_25 :
    m7hbbr_05ba_odBoxOk 4
      ⟨386, 387, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od4_26 :
    m7hbbr_05ba_odBoxOk 4
      ⟨387, 388, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od4_27 :
    m7hbbr_05ba_odBoxOk 4
      ⟨388, 389, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od4_28 :
    m7hbbr_05ba_odBoxOk 4
      ⟨389, 390, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od4_29 :
    m7hbbr_05ba_odBoxOk 4
      ⟨390, 391, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od4_30 :
    m7hbbr_05ba_odBoxOk 4
      ⟨391, 392, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od4_31 :
    m7hbbr_05ba_odBoxOk 4
      ⟨392, 393, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od4_32 :
    m7hbbr_05ba_odBoxOk 4
      ⟨393, 394, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od4_33 :
    m7hbbr_05ba_odBoxOk 4
      ⟨394, 395, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od4_34 :
    m7hbbr_05ba_odBoxOk 4
      ⟨395, 396, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od4_35 :
    m7hbbr_05ba_odBoxOk 4
      ⟨396, 397, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od4_36 :
    m7hbbr_05ba_odBoxOk 4
      ⟨397, 398, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od4_37 :
    m7hbbr_05ba_odBoxOk 4
      ⟨398, 399, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od4_38 :
    m7hbbr_05ba_odBoxOk 4
      ⟨399, 400, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od4_39 :
    m7hbbr_05ba_odBoxOk 4
      ⟨400, 401, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od4_40 :
    m7hbbr_05ba_odBoxOk 4
      ⟨401, 402, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od4_41 :
    m7hbbr_05ba_odBoxOk 4
      ⟨201, 202, 32, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od4_42 :
    m7hbbr_05ba_odBoxOk 4
      ⟨202, 203, 32, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od4_43 :
    m7hbbr_05ba_odBoxOk 4
      ⟨203, 204, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od4_44 :
    m7hbbr_05ba_odBoxOk 4
      ⟨204, 205, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od4_45 :
    m7hbbr_05ba_odBoxOk 4
      ⟨205, 206, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od4_46 :
    m7hbbr_05ba_odBoxOk 4
      ⟨206, 207, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od4_47 :
    m7hbbr_05ba_odBoxOk 4
      ⟨207, 208, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od4_48 :
    m7hbbr_05ba_odBoxOk 4
      ⟨208, 209, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od4_49 :
    m7hbbr_05ba_odBoxOk 4
      ⟨209, 210, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od4_50 :
    m7hbbr_05ba_odBoxOk 4
      ⟨210, 211, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od4_51 :
    m7hbbr_05ba_odBoxOk 4
      ⟨211, 212, 32, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od4_52 :
    m7hbbr_05ba_odBoxOk 4
      ⟨212, 213, 32, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od4_53 :
    m7hbbr_05ba_odBoxOk 4
      ⟨213, 214, 32, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od4_54 :
    m7hbbr_05ba_odBoxOk 4
      ⟨214, 215, 32, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od4_55 :
    m7hbbr_05ba_odBoxOk 4
      ⟨215, 217, 32, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od4_56 :
    m7hbbr_05ba_odBoxOk 4
      ⟨217, 219, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od4_57 :
    m7hbbr_05ba_odBoxOk 4
      ⟨219, 221, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od4_58 :
    m7hbbr_05ba_odBoxOk 4
      ⟨221, 223, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od4_59 :
    m7hbbr_05ba_odBoxOk 4
      ⟨223, 225, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od4_60 :
    m7hbbr_05ba_odBoxOk 4
      ⟨225, 227, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od4_61 :
    m7hbbr_05ba_odBoxOk 4
      ⟨227, 229, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od4_62 :
    m7hbbr_05ba_odBoxOk 4
      ⟨229, 231, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od4_63 :
    m7hbbr_05ba_odBoxOk 4
      ⟨231, 233, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od4_64 :
    m7hbbr_05ba_odBoxOk 4
      ⟨233, 235, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od4_65 :
    m7hbbr_05ba_odBoxOk 4
      ⟨235, 237, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od4_66 :
    m7hbbr_05ba_odBoxOk 4
      ⟨237, 239, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od4_67 :
    m7hbbr_05ba_odBoxOk 4
      ⟨239, 241, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od4_68 :
    m7hbbr_05ba_odBoxOk 4
      ⟨241, 243, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od4_69 :
    m7hbbr_05ba_odBoxOk 4
      ⟨243, 245, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od4_70 :
    m7hbbr_05ba_odBoxOk 4
      ⟨245, 247, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od4_71 :
    m7hbbr_05ba_odBoxOk 4
      ⟨247, 249, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od4_72 :
    m7hbbr_05ba_odBoxOk 4
      ⟨249, 251, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od4_73 :
    m7hbbr_05ba_odBoxOk 4
      ⟨251, 253, 32, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od4_74 :
    m7hbbr_05ba_odBoxOk 4
      ⟨253, 255, 32, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od4_75 :
    m7hbbr_05ba_odBoxOk 4
      ⟨255, 257, 32, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od4_76 :
    m7hbbr_05ba_odBoxOk 4
      ⟨257, 259, 32, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od4_77 :
    m7hbbr_05ba_odBoxOk 4
      ⟨259, 261, 32, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od4_78 :
    m7hbbr_05ba_odBoxOk 4
      ⟨261, 263, 32, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od4_79 :
    m7hbbr_05ba_odBoxOk 4
      ⟨263, 265, 32, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od4_80 :
    m7hbbr_05ba_odBoxOk 4
      ⟨265, 267, 32, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od4_81 :
    m7hbbr_05ba_odBoxOk 4
      ⟨267, 269, 32, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od4_82 :
    m7hbbr_05ba_odBoxOk 4
      ⟨269, 271, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od4_83 :
    m7hbbr_05ba_odBoxOk 4
      ⟨271, 273, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od4_84 :
    m7hbbr_05ba_odBoxOk 4
      ⟨273, 275, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od4_85 :
    m7hbbr_05ba_odBoxOk 4
      ⟨275, 277, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od4_86 :
    m7hbbr_05ba_odBoxOk 4
      ⟨277, 279, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od4_87 :
    m7hbbr_05ba_odBoxOk 4
      ⟨279, 281, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od4_88 :
    m7hbbr_05ba_odBoxOk 4
      ⟨281, 283, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od4_89 :
    m7hbbr_05ba_odBoxOk 4
      ⟨283, 285, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od4_90 :
    m7hbbr_05ba_odBoxOk 4
      ⟨285, 287, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od4_91 :
    m7hbbr_05ba_odBoxOk 4
      ⟨287, 289, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od4_92 :
    m7hbbr_05ba_odBoxOk 4
      ⟨289, 291, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od4_93 :
    m7hbbr_05ba_odBoxOk 4
      ⟨291, 295, 32, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od4_94 :
    m7hbbr_05ba_odBoxOk 4
      ⟨295, 299, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od4_95 :
    m7hbbr_05ba_odBoxOk 4
      ⟨299, 303, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od4_96 :
    m7hbbr_05ba_odBoxOk 4
      ⟨303, 307, 32, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od4_97 :
    m7hbbr_05ba_odBoxOk 4
      ⟨307, 311, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od4_98 :
    m7hbbr_05ba_odBoxOk 4
      ⟨311, 315, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od4_99 :
    m7hbbr_05ba_odBoxOk 4
      ⟨315, 319, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od4_100 :
    m7hbbr_05ba_odBoxOk 4
      ⟨319, 323, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od4_101 :
    m7hbbr_05ba_odBoxOk 4
      ⟨323, 327, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od4_102 :
    m7hbbr_05ba_odBoxOk 4
      ⟨327, 331, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od4_103 :
    m7hbbr_05ba_odBoxOk 4
      ⟨331, 335, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od4_104 :
    m7hbbr_05ba_odBoxOk 4
      ⟨335, 339, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od4_105 :
    m7hbbr_05ba_odBoxOk 4
      ⟨339, 343, 32, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od4_106 :
    m7hbbr_05ba_odBoxOk 4
      ⟨343, 347, 32, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od4_107 :
    m7hbbr_05ba_odBoxOk 4
      ⟨347, 351, 32, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od4_108 :
    m7hbbr_05ba_odBoxOk 4
      ⟨351, 355, 32, 38, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od4_109 :
    m7hbbr_05ba_odBoxOk 4
      ⟨355, 359, 32, 37, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od4_110 :
    m7hbbr_05ba_odBoxOk 4
      ⟨359, 363, 32, 37, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od4_111 :
    m7hbbr_05ba_odBoxOk 4
      ⟨363, 371, 32, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od4_112 :
    m7hbbr_05ba_odBoxOk 4
      ⟨371, 379, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od4_113 :
    m7hbbr_05ba_odBoxOk 4
      ⟨379, 387, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od4_114 :
    m7hbbr_05ba_odBoxOk 4
      ⟨387, 395, 32, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od4_115 :
    m7hbbr_05ba_odBoxOk 4
      ⟨395, 403, 32, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od4_116 :
    m7hbbr_05ba_odBoxOk 4
      ⟨403, 411, 32, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od4_117 :
    m7hbbr_05ba_odBoxOk 4
      ⟨411, 419, 32, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od4_118 :
    m7hbbr_05ba_odBoxOk 4
      ⟨419, 427, 32, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od4_119 :
    m7hbbr_05ba_odBoxOk 4
      ⟨427, 435, 32, 35, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od4_120 :
    m7hbbr_05ba_odBoxOk 4
      ⟨435, 443, 32, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od4_121 :
    m7hbbr_05ba_odBoxOk 4
      ⟨443, 451, 32, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od4_122 :
    m7hbbr_05ba_odBoxOk 4
      ⟨451, 459, 32, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od4_123 :
    m7hbbr_05ba_odBoxOk 4
      ⟨459, 467, 32, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od4_124 :
    m7hbbr_05ba_odBoxOk 4
      ⟨467, 475, 32, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od4_125 :
    m7hbbr_05ba_odBoxOk 4
      ⟨475, 491, 32, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od4_126 :
    m7hbbr_05ba_odBoxOk 4
      ⟨491, 507, 32, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od4_127 :
    m7hbbr_05ba_odBoxOk 4
      ⟨507, 523, 32, 33, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od4_128 :
    m7hbbr_05ba_odBoxOk 4
      ⟨523, 539, 32, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od4_129 :
    m7hbbr_05ba_odBoxOk 4
      ⟨539, 555, 32, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od4_130 :
    m7hbbr_05ba_odBoxOk 4
      ⟨555, 571, 32, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od4_131 :
    m7hbbr_05ba_odBoxOk 4
      ⟨571, 587, 32, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od4_132 :
    m7hbbr_05ba_odBoxOk 4
      ⟨587, 603, 32, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od4_133 :
    m7hbbr_05ba_odBoxOk 4
      ⟨603, 619, 32, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od4_134 :
    m7hbbr_05ba_odBoxOk 4
      ⟨619, 635, 32, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od4_135 :
    m7hbbr_05ba_odBoxOk 4
      ⟨635, 651, 32, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od4_136 :
    m7hbbr_05ba_odBoxOk 4
      ⟨651, 667, 32, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od4_137 :
    m7hbbr_05ba_odBoxOk 4
      ⟨667, 683, 32, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od4_138 :
    m7hbbr_05ba_odBoxOk 4
      ⟨683, 699, 32, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od4_139 :
    m7hbbr_05ba_odBoxOk 4
      ⟨699, 731, 32, 27, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od4_140 :
    m7hbbr_05ba_odBoxOk 4
      ⟨731, 763, 32, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od4_141 :
    m7hbbr_05ba_odBoxOk 4
      ⟨763, 795, 32, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od4_142 :
    m7hbbr_05ba_odBoxOk 4
      ⟨795, 827, 32, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od4_143 :
    m7hbbr_05ba_odBoxOk 4
      ⟨827, 859, 32, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od4_144 :
    m7hbbr_05ba_odBoxOk 4
      ⟨859, 891, 32, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od4_145 :
    m7hbbr_05ba_odBoxOk 4
      ⟨891, 923, 32, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od4_146 :
    m7hbbr_05ba_odBoxOk 4
      ⟨923, 955, 32, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od4_147 :
    m7hbbr_05ba_odBoxOk 4
      ⟨955, 987, 32, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od4_148 :
    m7hbbr_05ba_odBoxOk 4
      ⟨987, 1019, 32, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od4_149 :
    m7hbbr_05ba_odBoxOk 4
      ⟨1019, 1051, 32, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od4_150 :
    m7hbbr_05ba_odBoxOk 4
      ⟨1051, 1083, 32, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od4_151 :
    m7hbbr_05ba_odBoxOk 4
      ⟨1083, 1115, 32, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od4_152 :
    m7hbbr_05ba_odBoxOk 4
      ⟨1115, 1147, 32, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od4_153 :
    m7hbbr_05ba_odBoxOk 4
      ⟨1147, 1211, 32, 13, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od4_154 :
    m7hbbr_05ba_odBoxOk 4
      ⟨1211, 1275, 32, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od4_155 :
    m7hbbr_05ba_odBoxOk 4
      ⟨1275, 1339, 32, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od4_156 :
    m7hbbr_05ba_odBoxOk 4
      ⟨1339, 1403, 32, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od4_157 :
    m7hbbr_05ba_odBoxOk 4
      ⟨1403, 1467, 32, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od4_158 :
    m7hbbr_05ba_odBoxOk 4
      ⟨1467, 1536, 32, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od4_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7hbbr_05ba_pPos m7hbbr_05ba_pNeg m7hbbr_05ba_pPosCol m7hbbr_05ba_pNegCol
      32936 32960 88050 88095 64000 4
      48 1
      225 32 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7hbbr_05ba_pPos m7hbbr_05ba_pNeg m7hbbr_05ba_pPosCol m7hbbr_05ba_pNegCol
      32936 32960 88050 88095 64000 4
      48 1
      5 1 (m7hbbr_05ba_od4_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od4_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od4_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od4_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od4_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od4_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od4_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od4_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od4_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od4_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od4_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od4_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od4_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od4_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od4_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od4_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od4_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od4_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od4_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od4_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od4_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od4_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od4_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od4_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od4_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od4_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od4_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od4_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od4_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od4_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od4_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od4_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od4_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od4_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od4_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od4_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od4_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od4_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od4_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od4_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od4_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od4_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od4_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od4_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od4_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od4_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od4_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od4_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od4_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od4_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od4_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od4_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od4_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od4_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od4_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od4_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od4_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od4_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od4_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od4_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od4_59 <|
  hr
private theorem m7hbbr_05ba_od4_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7hbbr_05ba_pPos m7hbbr_05ba_pNeg m7hbbr_05ba_pPosCol m7hbbr_05ba_pNegCol
      32936 32960 88050 88095 64000 4
      48 1
      435 32 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7hbbr_05ba_pPos m7hbbr_05ba_pNeg m7hbbr_05ba_pPosCol m7hbbr_05ba_pNegCol
      32936 32960 88050 88095 64000 4
      48 1
      225 32 (m7hbbr_05ba_od4_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od4_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od4_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od4_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od4_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od4_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od4_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od4_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od4_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od4_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od4_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od4_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od4_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od4_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od4_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od4_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od4_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od4_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od4_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od4_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od4_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od4_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od4_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od4_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od4_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od4_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od4_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od4_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od4_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od4_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od4_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od4_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od4_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od4_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od4_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od4_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od4_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od4_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od4_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od4_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od4_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od4_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od4_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od4_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od4_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od4_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od4_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od4_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od4_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od4_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od4_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od4_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od4_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od4_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od4_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od4_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od4_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od4_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od4_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od4_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od4_119 <|
  hr
private theorem m7hbbr_05ba_od4_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7hbbr_05ba_pPos m7hbbr_05ba_pNeg m7hbbr_05ba_pPosCol m7hbbr_05ba_pNegCol
      32936 32960 88050 88095 64000 4
      48 1
      435 32 m7hbbr_05ba_od4_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od4_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od4_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od4_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od4_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od4_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od4_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od4_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od4_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od4_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od4_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od4_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od4_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od4_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od4_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od4_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od4_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od4_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od4_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od4_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od4_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od4_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od4_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od4_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od4_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od4_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od4_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od4_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od4_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od4_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od4_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od4_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od4_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od4_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od4_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od4_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od4_155 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od4_156 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od4_157 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od4_158 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m7hbbr_05ba_od4_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7hbbr_05ba_pPos m7hbbr_05ba_pNeg m7hbbr_05ba_pPosCol m7hbbr_05ba_pNegCol
      32936 32960 88050 88095 64000 4
      48 1
      5 1 m7hbbr_05ba_od4_boxes = true :=
  m7hbbr_05ba_od4_ok_s0 <|
  m7hbbr_05ba_od4_ok_s1 <|
  m7hbbr_05ba_od4_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
