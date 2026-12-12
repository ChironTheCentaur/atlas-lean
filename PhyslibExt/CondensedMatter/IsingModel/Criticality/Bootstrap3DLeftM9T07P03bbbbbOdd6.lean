/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T07P03bbbbbCore

/-!
# Mixed Odd Chunk 6 for `[0.516875,0.517]x[1.397375,1.3975]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [6..6]` for `m9t07p_03bbbbb` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9t07p_03bbbbb_od6_0 :
    m9t07p_03bbbbb_odBoxOk 6
      ⟨112, 113, 16, 41, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od6_1 :
    m9t07p_03bbbbb_odBoxOk 6
      ⟨113, 115, 16, 41, 13, 4, true⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od6_2 :
    m9t07p_03bbbbb_odBoxOk 6
      ⟨115, 117, 16, 41, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od6_3 :
    m9t07p_03bbbbb_odBoxOk 6
      ⟨117, 118, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od6_4 :
    m9t07p_03bbbbb_odBoxOk 6
      ⟨118, 119, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od6_5 :
    m9t07p_03bbbbb_odBoxOk 6
      ⟨119, 120, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od6_6 :
    m9t07p_03bbbbb_odBoxOk 6
      ⟨120, 121, 16, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od6_7 :
    m9t07p_03bbbbb_odBoxOk 6
      ⟨121, 122, 16, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od6_8 :
    m9t07p_03bbbbb_odBoxOk 6
      ⟨122, 123, 16, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od6_9 :
    m9t07p_03bbbbb_odBoxOk 6
      ⟨246, 247, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od6_10 :
    m9t07p_03bbbbb_odBoxOk 6
      ⟨247, 248, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od6_11 :
    m9t07p_03bbbbb_odBoxOk 6
      ⟨248, 249, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od6_12 :
    m9t07p_03bbbbb_odBoxOk 6
      ⟨249, 250, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od6_13 :
    m9t07p_03bbbbb_odBoxOk 6
      ⟨250, 251, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od6_14 :
    m9t07p_03bbbbb_odBoxOk 6
      ⟨251, 252, 32, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od6_15 :
    m9t07p_03bbbbb_odBoxOk 6
      ⟨504, 505, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od6_16 :
    m9t07p_03bbbbb_odBoxOk 6
      ⟨505, 506, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od6_17 :
    m9t07p_03bbbbb_odBoxOk 6
      ⟨506, 507, 64, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od6_18 :
    m9t07p_03bbbbb_odBoxOk 6
      ⟨1014, 1015, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od6_19 :
    m9t07p_03bbbbb_odBoxOk 6
      ⟨1015, 1016, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od6_20 :
    m9t07p_03bbbbb_odBoxOk 6
      ⟨1016, 1017, 128, 41, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od6_21 :
    m9t07p_03bbbbb_odBoxOk 6
      ⟨1017, 1018, 128, 41, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od6_22 :
    m9t07p_03bbbbb_odBoxOk 6
      ⟨1018, 1019, 128, 41, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od6_23 :
    m9t07p_03bbbbb_odBoxOk 6
      ⟨1019, 1020, 128, 41, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od6_24 :
    m9t07p_03bbbbb_odBoxOk 6
      ⟨1020, 1021, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od6_25 :
    m9t07p_03bbbbb_odBoxOk 6
      ⟨1021, 1022, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od6_26 :
    m9t07p_03bbbbb_odBoxOk 6
      ⟨511, 512, 64, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od6_27 :
    m9t07p_03bbbbb_odBoxOk 6
      ⟨512, 513, 64, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od6_28 :
    m9t07p_03bbbbb_odBoxOk 6
      ⟨513, 514, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od6_29 :
    m9t07p_03bbbbb_odBoxOk 6
      ⟨257, 258, 32, 40, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od6_30 :
    m9t07p_03bbbbb_odBoxOk 6
      ⟨258, 259, 32, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od6_31 :
    m9t07p_03bbbbb_odBoxOk 6
      ⟨259, 260, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od6_32 :
    m9t07p_03bbbbb_odBoxOk 6
      ⟨260, 261, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od6_33 :
    m9t07p_03bbbbb_odBoxOk 6
      ⟨261, 262, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od6_34 :
    m9t07p_03bbbbb_odBoxOk 6
      ⟨131, 132, 16, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od6_35 :
    m9t07p_03bbbbb_odBoxOk 6
      ⟨132, 133, 16, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od6_36 :
    m9t07p_03bbbbb_odBoxOk 6
      ⟨133, 134, 16, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od6_37 :
    m9t07p_03bbbbb_odBoxOk 6
      ⟨134, 135, 16, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od6_38 :
    m9t07p_03bbbbb_odBoxOk 6
      ⟨135, 136, 16, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od6_39 :
    m9t07p_03bbbbb_odBoxOk 6
      ⟨136, 137, 16, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od6_40 :
    m9t07p_03bbbbb_odBoxOk 6
      ⟨137, 138, 16, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od6_41 :
    m9t07p_03bbbbb_odBoxOk 6
      ⟨138, 139, 16, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od6_42 :
    m9t07p_03bbbbb_odBoxOk 6
      ⟨139, 140, 16, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od6_43 :
    m9t07p_03bbbbb_odBoxOk 6
      ⟨70, 71, 8, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od6_44 :
    m9t07p_03bbbbb_odBoxOk 6
      ⟨71, 72, 8, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od6_45 :
    m9t07p_03bbbbb_odBoxOk 6
      ⟨72, 73, 8, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od6_46 :
    m9t07p_03bbbbb_odBoxOk 6
      ⟨73, 74, 8, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od6_47 :
    m9t07p_03bbbbb_odBoxOk 6
      ⟨74, 75, 8, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od6_48 :
    m9t07p_03bbbbb_odBoxOk 6
      ⟨75, 76, 8, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od6_49 :
    m9t07p_03bbbbb_odBoxOk 6
      ⟨76, 77, 8, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od6_50 :
    m9t07p_03bbbbb_odBoxOk 6
      ⟨77, 78, 8, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od6_51 :
    m9t07p_03bbbbb_odBoxOk 6
      ⟨78, 79, 8, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od6_52 :
    m9t07p_03bbbbb_odBoxOk 6
      ⟨79, 80, 8, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od6_53 :
    m9t07p_03bbbbb_odBoxOk 6
      ⟨80, 81, 8, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od6_54 :
    m9t07p_03bbbbb_odBoxOk 6
      ⟨81, 82, 8, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od6_55 :
    m9t07p_03bbbbb_odBoxOk 6
      ⟨82, 83, 8, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od6_56 :
    m9t07p_03bbbbb_odBoxOk 6
      ⟨83, 84, 8, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od6_57 :
    m9t07p_03bbbbb_odBoxOk 6
      ⟨84, 85, 8, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od6_58 :
    m9t07p_03bbbbb_odBoxOk 6
      ⟨85, 86, 8, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od6_59 :
    m9t07p_03bbbbb_odBoxOk 6
      ⟨86, 87, 8, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od6_60 :
    m9t07p_03bbbbb_odBoxOk 6
      ⟨87, 88, 8, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od6_61 :
    m9t07p_03bbbbb_odBoxOk 6
      ⟨176, 177, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od6_62 :
    m9t07p_03bbbbb_odBoxOk 6
      ⟨177, 178, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od6_63 :
    m9t07p_03bbbbb_odBoxOk 6
      ⟨178, 179, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od6_64 :
    m9t07p_03bbbbb_odBoxOk 6
      ⟨179, 180, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od6_65 :
    m9t07p_03bbbbb_odBoxOk 6
      ⟨180, 181, 16, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od6_66 :
    m9t07p_03bbbbb_odBoxOk 6
      ⟨181, 182, 16, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od6_67 :
    m9t07p_03bbbbb_odBoxOk 6
      ⟨182, 183, 16, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od6_68 :
    m9t07p_03bbbbb_odBoxOk 6
      ⟨183, 184, 16, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od6_69 :
    m9t07p_03bbbbb_odBoxOk 6
      ⟨184, 185, 16, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od6_70 :
    m9t07p_03bbbbb_odBoxOk 6
      ⟨185, 186, 16, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od6_71 :
    m9t07p_03bbbbb_odBoxOk 6
      ⟨186, 187, 16, 37, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od6_72 :
    m9t07p_03bbbbb_odBoxOk 6
      ⟨374, 375, 32, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od6_73 :
    m9t07p_03bbbbb_odBoxOk 6
      ⟨375, 376, 32, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od6_74 :
    m9t07p_03bbbbb_odBoxOk 6
      ⟨376, 377, 32, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od6_75 :
    m9t07p_03bbbbb_odBoxOk 6
      ⟨377, 378, 32, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od6_76 :
    m9t07p_03bbbbb_odBoxOk 6
      ⟨378, 379, 32, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od6_77 :
    m9t07p_03bbbbb_odBoxOk 6
      ⟨379, 380, 32, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od6_78 :
    m9t07p_03bbbbb_odBoxOk 6
      ⟨380, 381, 32, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od6_79 :
    m9t07p_03bbbbb_odBoxOk 6
      ⟨381, 382, 32, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od6_80 :
    m9t07p_03bbbbb_odBoxOk 6
      ⟨382, 383, 32, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od6_81 :
    m9t07p_03bbbbb_odBoxOk 6
      ⟨383, 384, 32, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od6_82 :
    m9t07p_03bbbbb_odBoxOk 6
      ⟨384, 385, 32, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od6_83 :
    m9t07p_03bbbbb_odBoxOk 6
      ⟨385, 386, 32, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od6_84 :
    m9t07p_03bbbbb_odBoxOk 6
      ⟨386, 387, 32, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od6_85 :
    m9t07p_03bbbbb_odBoxOk 6
      ⟨387, 388, 32, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od6_86 :
    m9t07p_03bbbbb_odBoxOk 6
      ⟨388, 389, 32, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od6_87 :
    m9t07p_03bbbbb_odBoxOk 6
      ⟨389, 391, 32, 36, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od6_88 :
    m9t07p_03bbbbb_odBoxOk 6
      ⟨391, 393, 32, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od6_89 :
    m9t07p_03bbbbb_odBoxOk 6
      ⟨393, 395, 32, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od6_90 :
    m9t07p_03bbbbb_odBoxOk 6
      ⟨395, 397, 32, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od6_91 :
    m9t07p_03bbbbb_odBoxOk 6
      ⟨397, 399, 32, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od6_92 :
    m9t07p_03bbbbb_odBoxOk 6
      ⟨399, 401, 32, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od6_93 :
    m9t07p_03bbbbb_odBoxOk 6
      ⟨401, 403, 32, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od6_94 :
    m9t07p_03bbbbb_odBoxOk 6
      ⟨403, 405, 32, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od6_95 :
    m9t07p_03bbbbb_odBoxOk 6
      ⟨405, 409, 32, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od6_96 :
    m9t07p_03bbbbb_odBoxOk 6
      ⟨409, 413, 32, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od6_97 :
    m9t07p_03bbbbb_odBoxOk 6
      ⟨413, 417, 32, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od6_98 :
    m9t07p_03bbbbb_odBoxOk 6
      ⟨417, 421, 32, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od6_99 :
    m9t07p_03bbbbb_odBoxOk 6
      ⟨421, 425, 32, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od6_100 :
    m9t07p_03bbbbb_odBoxOk 6
      ⟨425, 429, 32, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od6_101 :
    m9t07p_03bbbbb_odBoxOk 6
      ⟨429, 433, 32, 35, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od6_102 :
    m9t07p_03bbbbb_odBoxOk 6
      ⟨433, 437, 32, 35, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od6_103 :
    m9t07p_03bbbbb_odBoxOk 6
      ⟨437, 441, 32, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od6_104 :
    m9t07p_03bbbbb_odBoxOk 6
      ⟨441, 449, 32, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od6_105 :
    m9t07p_03bbbbb_odBoxOk 6
      ⟨449, 457, 32, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od6_106 :
    m9t07p_03bbbbb_odBoxOk 6
      ⟨457, 465, 32, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od6_107 :
    m9t07p_03bbbbb_odBoxOk 6
      ⟨465, 473, 32, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od6_108 :
    m9t07p_03bbbbb_odBoxOk 6
      ⟨473, 481, 32, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od6_109 :
    m9t07p_03bbbbb_odBoxOk 6
      ⟨481, 489, 32, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od6_110 :
    m9t07p_03bbbbb_odBoxOk 6
      ⟨489, 497, 32, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od6_111 :
    m9t07p_03bbbbb_odBoxOk 6
      ⟨497, 505, 32, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od6_112 :
    m9t07p_03bbbbb_odBoxOk 6
      ⟨505, 513, 32, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od6_113 :
    m9t07p_03bbbbb_odBoxOk 6
      ⟨513, 521, 32, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od6_114 :
    m9t07p_03bbbbb_odBoxOk 6
      ⟨521, 529, 32, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od6_115 :
    m9t07p_03bbbbb_odBoxOk 6
      ⟨529, 545, 32, 32, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od6_116 :
    m9t07p_03bbbbb_odBoxOk 6
      ⟨545, 561, 32, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od6_117 :
    m9t07p_03bbbbb_odBoxOk 6
      ⟨561, 577, 32, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od6_118 :
    m9t07p_03bbbbb_odBoxOk 6
      ⟨577, 593, 32, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od6_119 :
    m9t07p_03bbbbb_odBoxOk 6
      ⟨593, 609, 32, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od6_120 :
    m9t07p_03bbbbb_odBoxOk 6
      ⟨609, 625, 32, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od6_121 :
    m9t07p_03bbbbb_odBoxOk 6
      ⟨625, 641, 32, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od6_122 :
    m9t07p_03bbbbb_odBoxOk 6
      ⟨641, 657, 32, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od6_123 :
    m9t07p_03bbbbb_odBoxOk 6
      ⟨657, 673, 32, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od6_124 :
    m9t07p_03bbbbb_odBoxOk 6
      ⟨673, 689, 32, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od6_125 :
    m9t07p_03bbbbb_odBoxOk 6
      ⟨689, 705, 32, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od6_126 :
    m9t07p_03bbbbb_odBoxOk 6
      ⟨705, 721, 32, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od6_127 :
    m9t07p_03bbbbb_odBoxOk 6
      ⟨721, 753, 32, 26, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od6_128 :
    m9t07p_03bbbbb_odBoxOk 6
      ⟨753, 785, 32, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od6_129 :
    m9t07p_03bbbbb_odBoxOk 6
      ⟨785, 817, 32, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od6_130 :
    m9t07p_03bbbbb_odBoxOk 6
      ⟨817, 849, 32, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od6_131 :
    m9t07p_03bbbbb_odBoxOk 6
      ⟨849, 881, 32, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od6_132 :
    m9t07p_03bbbbb_odBoxOk 6
      ⟨881, 913, 32, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od6_133 :
    m9t07p_03bbbbb_odBoxOk 6
      ⟨913, 945, 32, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od6_134 :
    m9t07p_03bbbbb_odBoxOk 6
      ⟨945, 977, 32, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od6_135 :
    m9t07p_03bbbbb_odBoxOk 6
      ⟨977, 1009, 32, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od6_136 :
    m9t07p_03bbbbb_odBoxOk 6
      ⟨1009, 1041, 32, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od6_137 :
    m9t07p_03bbbbb_odBoxOk 6
      ⟨1041, 1073, 32, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od6_138 :
    m9t07p_03bbbbb_odBoxOk 6
      ⟨1073, 1105, 32, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od6_139 :
    m9t07p_03bbbbb_odBoxOk 6
      ⟨1105, 1137, 32, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od6_140 :
    m9t07p_03bbbbb_odBoxOk 6
      ⟨1137, 1169, 32, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od6_141 :
    m9t07p_03bbbbb_odBoxOk 6
      ⟨1169, 1233, 32, 12, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od6_142 :
    m9t07p_03bbbbb_odBoxOk 6
      ⟨1233, 1297, 32, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od6_143 :
    m9t07p_03bbbbb_odBoxOk 6
      ⟨1297, 1361, 32, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od6_144 :
    m9t07p_03bbbbb_odBoxOk 6
      ⟨1361, 1425, 32, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od6_145 :
    m9t07p_03bbbbb_odBoxOk 6
      ⟨2850, 2961, 64, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od6_146 :
    m9t07p_03bbbbb_odBoxOk 6
      ⟨2961, 3072, 64, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od6_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07p_03bbbbb_pPos m9t07p_03bbbbb_pNeg m9t07p_03bbbbb_pPosCol m9t07p_03bbbbb_pNegCol
      4135 4136 11179 11180 8000 6
      48 1
      87 8 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07p_03bbbbb_pPos m9t07p_03bbbbb_pNeg m9t07p_03bbbbb_pPosCol m9t07p_03bbbbb_pNegCol
      4135 4136 11179 11180 8000 6
      48 1
      7 1 (m9t07p_03bbbbb_od6_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od6_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od6_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od6_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od6_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od6_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od6_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od6_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od6_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od6_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od6_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od6_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od6_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od6_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od6_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od6_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od6_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od6_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od6_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od6_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od6_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od6_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od6_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od6_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od6_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od6_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od6_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od6_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od6_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od6_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od6_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od6_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od6_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od6_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od6_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od6_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od6_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od6_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od6_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od6_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od6_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od6_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od6_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od6_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od6_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od6_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od6_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od6_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od6_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od6_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od6_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od6_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od6_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od6_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od6_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od6_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od6_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od6_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od6_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od6_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od6_59 <|
  hr
private theorem m9t07p_03bbbbb_od6_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07p_03bbbbb_pPos m9t07p_03bbbbb_pNeg m9t07p_03bbbbb_pPosCol m9t07p_03bbbbb_pNegCol
      4135 4136 11179 11180 8000 6
      48 1
      609 32 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07p_03bbbbb_pPos m9t07p_03bbbbb_pNeg m9t07p_03bbbbb_pPosCol m9t07p_03bbbbb_pNegCol
      4135 4136 11179 11180 8000 6
      48 1
      87 8 (m9t07p_03bbbbb_od6_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od6_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od6_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od6_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od6_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od6_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od6_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od6_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od6_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od6_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od6_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od6_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od6_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od6_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od6_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od6_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od6_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od6_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od6_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od6_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od6_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od6_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od6_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od6_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od6_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od6_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od6_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od6_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od6_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od6_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od6_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od6_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od6_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od6_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od6_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od6_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od6_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od6_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od6_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od6_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od6_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od6_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od6_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od6_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od6_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od6_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od6_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od6_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od6_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od6_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od6_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od6_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od6_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od6_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od6_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od6_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od6_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od6_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od6_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od6_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od6_119 <|
  hr
private theorem m9t07p_03bbbbb_od6_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07p_03bbbbb_pPos m9t07p_03bbbbb_pNeg m9t07p_03bbbbb_pPosCol m9t07p_03bbbbb_pNegCol
      4135 4136 11179 11180 8000 6
      48 1
      609 32 m9t07p_03bbbbb_od6_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od6_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od6_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od6_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od6_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od6_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od6_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od6_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od6_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od6_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od6_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od6_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od6_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od6_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od6_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od6_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od6_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od6_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od6_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od6_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od6_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od6_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od6_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od6_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od6_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od6_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od6_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od6_146 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m9t07p_03bbbbb_od6_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07p_03bbbbb_pPos m9t07p_03bbbbb_pNeg m9t07p_03bbbbb_pPosCol m9t07p_03bbbbb_pNegCol
      4135 4136 11179 11180 8000 6
      48 1
      7 1 m9t07p_03bbbbb_od6_boxes = true :=
  m9t07p_03bbbbb_od6_ok_s0 <|
  m9t07p_03bbbbb_od6_ok_s1 <|
  m9t07p_03bbbbb_od6_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
