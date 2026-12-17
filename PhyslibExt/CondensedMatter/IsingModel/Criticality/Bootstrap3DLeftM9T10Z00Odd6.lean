/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T10Z00Core

/-!
# Mixed Odd Chunk 6 for `[0.516875,0.517]x[1.402,1.40225]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [6..6]` for `m9t10z_00` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9t10z_00_od6_0 :
    m9t10z_00_odBoxOk 6
      ⟨112, 113, 16, 41, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od6_1 :
    m9t10z_00_odBoxOk 6
      ⟨113, 114, 16, 41, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od6_2 :
    m9t10z_00_odBoxOk 6
      ⟨114, 115, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od6_3 :
    m9t10z_00_odBoxOk 6
      ⟨115, 116, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od6_4 :
    m9t10z_00_odBoxOk 6
      ⟨116, 117, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od6_5 :
    m9t10z_00_odBoxOk 6
      ⟨117, 118, 16, 41, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od6_6 :
    m9t10z_00_odBoxOk 6
      ⟨118, 119, 16, 41, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od6_7 :
    m9t10z_00_odBoxOk 6
      ⟨119, 120, 16, 41, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od6_8 :
    m9t10z_00_odBoxOk 6
      ⟨240, 241, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od6_9 :
    m9t10z_00_odBoxOk 6
      ⟨241, 242, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od6_10 :
    m9t10z_00_odBoxOk 6
      ⟨242, 243, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od6_11 :
    m9t10z_00_odBoxOk 6
      ⟨243, 244, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od6_12 :
    m9t10z_00_odBoxOk 6
      ⟨244, 245, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od6_13 :
    m9t10z_00_odBoxOk 6
      ⟨245, 246, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od6_14 :
    m9t10z_00_odBoxOk 6
      ⟨246, 247, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od6_15 :
    m9t10z_00_odBoxOk 6
      ⟨247, 248, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od6_16 :
    m9t10z_00_odBoxOk 6
      ⟨248, 249, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od6_17 :
    m9t10z_00_odBoxOk 6
      ⟨249, 250, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od6_18 :
    m9t10z_00_odBoxOk 6
      ⟨250, 251, 32, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od6_19 :
    m9t10z_00_odBoxOk 6
      ⟨502, 503, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od6_20 :
    m9t10z_00_odBoxOk 6
      ⟨503, 504, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od6_21 :
    m9t10z_00_odBoxOk 6
      ⟨504, 505, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od6_22 :
    m9t10z_00_odBoxOk 6
      ⟨505, 506, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od6_23 :
    m9t10z_00_odBoxOk 6
      ⟨506, 507, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od6_24 :
    m9t10z_00_odBoxOk 6
      ⟨507, 508, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od6_25 :
    m9t10z_00_odBoxOk 6
      ⟨508, 509, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od6_26 :
    m9t10z_00_odBoxOk 6
      ⟨509, 510, 64, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od6_27 :
    m9t10z_00_odBoxOk 6
      ⟨510, 511, 64, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od6_28 :
    m9t10z_00_odBoxOk 6
      ⟨1022, 1023, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od6_29 :
    m9t10z_00_odBoxOk 6
      ⟨1023, 1024, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od6_30 :
    m9t10z_00_odBoxOk 6
      ⟨1024, 1025, 128, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od6_31 :
    m9t10z_00_odBoxOk 6
      ⟨1025, 1026, 128, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od6_32 :
    m9t10z_00_odBoxOk 6
      ⟨1026, 1027, 128, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od6_33 :
    m9t10z_00_odBoxOk 6
      ⟨1027, 1028, 128, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od6_34 :
    m9t10z_00_odBoxOk 6
      ⟨1028, 1029, 128, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od6_35 :
    m9t10z_00_odBoxOk 6
      ⟨1029, 1030, 128, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od6_36 :
    m9t10z_00_odBoxOk 6
      ⟨515, 516, 64, 40, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od6_37 :
    m9t10z_00_odBoxOk 6
      ⟨516, 517, 64, 40, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od6_38 :
    m9t10z_00_odBoxOk 6
      ⟨517, 518, 64, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od6_39 :
    m9t10z_00_odBoxOk 6
      ⟨518, 519, 64, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od6_40 :
    m9t10z_00_odBoxOk 6
      ⟨519, 520, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od6_41 :
    m9t10z_00_odBoxOk 6
      ⟨520, 521, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od6_42 :
    m9t10z_00_odBoxOk 6
      ⟨521, 522, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od6_43 :
    m9t10z_00_odBoxOk 6
      ⟨522, 523, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od6_44 :
    m9t10z_00_odBoxOk 6
      ⟨523, 524, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od6_45 :
    m9t10z_00_odBoxOk 6
      ⟨524, 525, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od6_46 :
    m9t10z_00_odBoxOk 6
      ⟨525, 526, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od6_47 :
    m9t10z_00_odBoxOk 6
      ⟨263, 264, 32, 40, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od6_48 :
    m9t10z_00_odBoxOk 6
      ⟨264, 265, 32, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od6_49 :
    m9t10z_00_odBoxOk 6
      ⟨265, 266, 32, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od6_50 :
    m9t10z_00_odBoxOk 6
      ⟨266, 267, 32, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od6_51 :
    m9t10z_00_odBoxOk 6
      ⟨267, 268, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od6_52 :
    m9t10z_00_odBoxOk 6
      ⟨268, 269, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od6_53 :
    m9t10z_00_odBoxOk 6
      ⟨269, 270, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od6_54 :
    m9t10z_00_odBoxOk 6
      ⟨270, 271, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od6_55 :
    m9t10z_00_odBoxOk 6
      ⟨271, 272, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od6_56 :
    m9t10z_00_odBoxOk 6
      ⟨272, 273, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od6_57 :
    m9t10z_00_odBoxOk 6
      ⟨273, 274, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od6_58 :
    m9t10z_00_odBoxOk 6
      ⟨274, 275, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od6_59 :
    m9t10z_00_odBoxOk 6
      ⟨275, 276, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od6_60 :
    m9t10z_00_odBoxOk 6
      ⟨276, 277, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od6_61 :
    m9t10z_00_odBoxOk 6
      ⟨277, 278, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od6_62 :
    m9t10z_00_odBoxOk 6
      ⟨278, 279, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od6_63 :
    m9t10z_00_odBoxOk 6
      ⟨279, 280, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od6_64 :
    m9t10z_00_odBoxOk 6
      ⟨280, 281, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od6_65 :
    m9t10z_00_odBoxOk 6
      ⟨281, 282, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od6_66 :
    m9t10z_00_odBoxOk 6
      ⟨282, 283, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od6_67 :
    m9t10z_00_odBoxOk 6
      ⟨283, 284, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od6_68 :
    m9t10z_00_odBoxOk 6
      ⟨284, 285, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od6_69 :
    m9t10z_00_odBoxOk 6
      ⟨285, 286, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od6_70 :
    m9t10z_00_odBoxOk 6
      ⟨286, 287, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od6_71 :
    m9t10z_00_odBoxOk 6
      ⟨287, 288, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od6_72 :
    m9t10z_00_odBoxOk 6
      ⟨288, 289, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od6_73 :
    m9t10z_00_odBoxOk 6
      ⟨289, 290, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od6_74 :
    m9t10z_00_odBoxOk 6
      ⟨290, 291, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od6_75 :
    m9t10z_00_odBoxOk 6
      ⟨291, 292, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od6_76 :
    m9t10z_00_odBoxOk 6
      ⟨292, 293, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od6_77 :
    m9t10z_00_odBoxOk 6
      ⟨293, 294, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od6_78 :
    m9t10z_00_odBoxOk 6
      ⟨294, 295, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od6_79 :
    m9t10z_00_odBoxOk 6
      ⟨295, 296, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od6_80 :
    m9t10z_00_odBoxOk 6
      ⟨296, 297, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od6_81 :
    m9t10z_00_odBoxOk 6
      ⟨297, 298, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od6_82 :
    m9t10z_00_odBoxOk 6
      ⟨298, 299, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od6_83 :
    m9t10z_00_odBoxOk 6
      ⟨299, 300, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od6_84 :
    m9t10z_00_odBoxOk 6
      ⟨300, 301, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od6_85 :
    m9t10z_00_odBoxOk 6
      ⟨301, 302, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od6_86 :
    m9t10z_00_odBoxOk 6
      ⟨302, 303, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od6_87 :
    m9t10z_00_odBoxOk 6
      ⟨303, 304, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od6_88 :
    m9t10z_00_odBoxOk 6
      ⟨304, 305, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od6_89 :
    m9t10z_00_odBoxOk 6
      ⟨305, 306, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od6_90 :
    m9t10z_00_odBoxOk 6
      ⟨306, 307, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od6_91 :
    m9t10z_00_odBoxOk 6
      ⟨307, 308, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od6_92 :
    m9t10z_00_odBoxOk 6
      ⟨308, 309, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od6_93 :
    m9t10z_00_odBoxOk 6
      ⟨309, 310, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od6_94 :
    m9t10z_00_odBoxOk 6
      ⟨310, 311, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od6_95 :
    m9t10z_00_odBoxOk 6
      ⟨311, 312, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od6_96 :
    m9t10z_00_odBoxOk 6
      ⟨312, 313, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od6_97 :
    m9t10z_00_odBoxOk 6
      ⟨313, 314, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od6_98 :
    m9t10z_00_odBoxOk 6
      ⟨314, 315, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od6_99 :
    m9t10z_00_odBoxOk 6
      ⟨315, 316, 32, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od6_100 :
    m9t10z_00_odBoxOk 6
      ⟨316, 317, 32, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od6_101 :
    m9t10z_00_odBoxOk 6
      ⟨317, 318, 32, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od6_102 :
    m9t10z_00_odBoxOk 6
      ⟨318, 319, 32, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od6_103 :
    m9t10z_00_odBoxOk 6
      ⟨319, 320, 32, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od6_104 :
    m9t10z_00_odBoxOk 6
      ⟨320, 321, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od6_105 :
    m9t10z_00_odBoxOk 6
      ⟨321, 322, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od6_106 :
    m9t10z_00_odBoxOk 6
      ⟨322, 323, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od6_107 :
    m9t10z_00_odBoxOk 6
      ⟨323, 324, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od6_108 :
    m9t10z_00_odBoxOk 6
      ⟨324, 325, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od6_109 :
    m9t10z_00_odBoxOk 6
      ⟨325, 326, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od6_110 :
    m9t10z_00_odBoxOk 6
      ⟨326, 327, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od6_111 :
    m9t10z_00_odBoxOk 6
      ⟨327, 328, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od6_112 :
    m9t10z_00_odBoxOk 6
      ⟨328, 329, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od6_113 :
    m9t10z_00_odBoxOk 6
      ⟨329, 330, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od6_114 :
    m9t10z_00_odBoxOk 6
      ⟨330, 331, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od6_115 :
    m9t10z_00_odBoxOk 6
      ⟨331, 332, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od6_116 :
    m9t10z_00_odBoxOk 6
      ⟨332, 333, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od6_117 :
    m9t10z_00_odBoxOk 6
      ⟨333, 334, 32, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od6_118 :
    m9t10z_00_odBoxOk 6
      ⟨334, 335, 32, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od6_119 :
    m9t10z_00_odBoxOk 6
      ⟨335, 336, 32, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od6_120 :
    m9t10z_00_odBoxOk 6
      ⟨168, 169, 16, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od6_121 :
    m9t10z_00_odBoxOk 6
      ⟨169, 170, 16, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od6_122 :
    m9t10z_00_odBoxOk 6
      ⟨170, 171, 16, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od6_123 :
    m9t10z_00_odBoxOk 6
      ⟨171, 172, 16, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od6_124 :
    m9t10z_00_odBoxOk 6
      ⟨172, 173, 16, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od6_125 :
    m9t10z_00_odBoxOk 6
      ⟨173, 174, 16, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od6_126 :
    m9t10z_00_odBoxOk 6
      ⟨174, 175, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od6_127 :
    m9t10z_00_odBoxOk 6
      ⟨175, 176, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od6_128 :
    m9t10z_00_odBoxOk 6
      ⟨176, 177, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od6_129 :
    m9t10z_00_odBoxOk 6
      ⟨177, 178, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od6_130 :
    m9t10z_00_odBoxOk 6
      ⟨178, 179, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od6_131 :
    m9t10z_00_odBoxOk 6
      ⟨179, 180, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od6_132 :
    m9t10z_00_odBoxOk 6
      ⟨90, 91, 8, 37, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od6_133 :
    m9t10z_00_odBoxOk 6
      ⟨91, 92, 8, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od6_134 :
    m9t10z_00_odBoxOk 6
      ⟨92, 93, 8, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od6_135 :
    m9t10z_00_odBoxOk 6
      ⟨93, 94, 8, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od6_136 :
    m9t10z_00_odBoxOk 6
      ⟨94, 95, 8, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od6_137 :
    m9t10z_00_odBoxOk 6
      ⟨95, 96, 8, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od6_138 :
    m9t10z_00_odBoxOk 6
      ⟨96, 97, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od6_139 :
    m9t10z_00_odBoxOk 6
      ⟨97, 98, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od6_140 :
    m9t10z_00_odBoxOk 6
      ⟨98, 99, 8, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od6_141 :
    m9t10z_00_odBoxOk 6
      ⟨99, 100, 8, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od6_142 :
    m9t10z_00_odBoxOk 6
      ⟨100, 101, 8, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od6_143 :
    m9t10z_00_odBoxOk 6
      ⟨101, 102, 8, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od6_144 :
    m9t10z_00_odBoxOk 6
      ⟨102, 103, 8, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od6_145 :
    m9t10z_00_odBoxOk 6
      ⟨103, 105, 8, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od6_146 :
    m9t10z_00_odBoxOk 6
      ⟨105, 107, 8, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od6_147 :
    m9t10z_00_odBoxOk 6
      ⟨107, 109, 8, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od6_148 :
    m9t10z_00_odBoxOk 6
      ⟨109, 111, 8, 35, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od6_149 :
    m9t10z_00_odBoxOk 6
      ⟨111, 113, 8, 35, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od6_150 :
    m9t10z_00_odBoxOk 6
      ⟨113, 115, 8, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od6_151 :
    m9t10z_00_odBoxOk 6
      ⟨115, 117, 8, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od6_152 :
    m9t10z_00_odBoxOk 6
      ⟨117, 119, 8, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od6_153 :
    m9t10z_00_odBoxOk 6
      ⟨119, 121, 8, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od6_154 :
    m9t10z_00_odBoxOk 6
      ⟨121, 123, 8, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od6_155 :
    m9t10z_00_odBoxOk 6
      ⟨123, 125, 8, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od6_156 :
    m9t10z_00_odBoxOk 6
      ⟨125, 127, 8, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od6_157 :
    m9t10z_00_odBoxOk 6
      ⟨127, 129, 8, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od6_158 :
    m9t10z_00_odBoxOk 6
      ⟨129, 133, 8, 32, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od6_159 :
    m9t10z_00_odBoxOk 6
      ⟨133, 137, 8, 32, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od6_160 :
    m9t10z_00_odBoxOk 6
      ⟨137, 141, 8, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od6_161 :
    m9t10z_00_odBoxOk 6
      ⟨141, 145, 8, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od6_162 :
    m9t10z_00_odBoxOk 6
      ⟨145, 149, 8, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od6_163 :
    m9t10z_00_odBoxOk 6
      ⟨149, 153, 8, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od6_164 :
    m9t10z_00_odBoxOk 6
      ⟨153, 157, 8, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od6_165 :
    m9t10z_00_odBoxOk 6
      ⟨157, 161, 8, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od6_166 :
    m9t10z_00_odBoxOk 6
      ⟨161, 165, 8, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od6_167 :
    m9t10z_00_odBoxOk 6
      ⟨165, 169, 8, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od6_168 :
    m9t10z_00_odBoxOk 6
      ⟨169, 173, 8, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od6_169 :
    m9t10z_00_odBoxOk 6
      ⟨173, 177, 8, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od6_170 :
    m9t10z_00_odBoxOk 6
      ⟨177, 181, 8, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od6_171 :
    m9t10z_00_odBoxOk 6
      ⟨181, 185, 8, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od6_172 :
    m9t10z_00_odBoxOk 6
      ⟨185, 193, 8, 25, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od6_173 :
    m9t10z_00_odBoxOk 6
      ⟨193, 201, 8, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od6_174 :
    m9t10z_00_odBoxOk 6
      ⟨201, 209, 8, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od6_175 :
    m9t10z_00_odBoxOk 6
      ⟨209, 217, 8, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od6_176 :
    m9t10z_00_odBoxOk 6
      ⟨217, 225, 8, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od6_177 :
    m9t10z_00_odBoxOk 6
      ⟨225, 233, 8, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od6_178 :
    m9t10z_00_odBoxOk 6
      ⟨233, 241, 8, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od6_179 :
    m9t10z_00_odBoxOk 6
      ⟨241, 249, 8, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od6_180 :
    m9t10z_00_odBoxOk 6
      ⟨249, 257, 8, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od6_181 :
    m9t10z_00_odBoxOk 6
      ⟨257, 265, 8, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od6_182 :
    m9t10z_00_odBoxOk 6
      ⟨265, 273, 8, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od6_183 :
    m9t10z_00_odBoxOk 6
      ⟨273, 281, 8, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od6_184 :
    m9t10z_00_odBoxOk 6
      ⟨281, 289, 8, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od6_185 :
    m9t10z_00_odBoxOk 6
      ⟨289, 297, 8, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od6_186 :
    m9t10z_00_odBoxOk 6
      ⟨297, 305, 8, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od6_187 :
    m9t10z_00_odBoxOk 6
      ⟨305, 321, 8, 10, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od6_188 :
    m9t10z_00_odBoxOk 6
      ⟨321, 337, 8, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od6_189 :
    m9t10z_00_odBoxOk 6
      ⟨337, 353, 8, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od6_190 :
    m9t10z_00_odBoxOk 6
      ⟨706, 737, 16, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od6_191 :
    m9t10z_00_odBoxOk 6
      ⟨737, 768, 16, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od6_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t10z_00_pPos m9t10z_00_pNeg m9t10z_00_pPosCol m9t10z_00_pNegCol
      4135 4136 11216 11218 8000 6
      48 1
      276 32 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t10z_00_pPos m9t10z_00_pNeg m9t10z_00_pPosCol m9t10z_00_pNegCol
      4135 4136 11216 11218 8000 6
      48 1
      7 1 (m9t10z_00_od6_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od6_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od6_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od6_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od6_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od6_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od6_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od6_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od6_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od6_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od6_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od6_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od6_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od6_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od6_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od6_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od6_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od6_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od6_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od6_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od6_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od6_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od6_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od6_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od6_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od6_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od6_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od6_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od6_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od6_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od6_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od6_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od6_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od6_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od6_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od6_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od6_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od6_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od6_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od6_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od6_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od6_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od6_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od6_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od6_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od6_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od6_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od6_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od6_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od6_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od6_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od6_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od6_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od6_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od6_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od6_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od6_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od6_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od6_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od6_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od6_59 <|
  hr
private theorem m9t10z_00_od6_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t10z_00_pPos m9t10z_00_pNeg m9t10z_00_pPosCol m9t10z_00_pNegCol
      4135 4136 11216 11218 8000 6
      48 1
      336 32 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t10z_00_pPos m9t10z_00_pNeg m9t10z_00_pPosCol m9t10z_00_pNegCol
      4135 4136 11216 11218 8000 6
      48 1
      276 32 (m9t10z_00_od6_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od6_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od6_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od6_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od6_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od6_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od6_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od6_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od6_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od6_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od6_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od6_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od6_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od6_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od6_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od6_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od6_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od6_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od6_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od6_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od6_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od6_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od6_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od6_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od6_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od6_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od6_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od6_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od6_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od6_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od6_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od6_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od6_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od6_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od6_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od6_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od6_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od6_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od6_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od6_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od6_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od6_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od6_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od6_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od6_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od6_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od6_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od6_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od6_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od6_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od6_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od6_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od6_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od6_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od6_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od6_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od6_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od6_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od6_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od6_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od6_119 <|
  hr
private theorem m9t10z_00_od6_ok_s2 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t10z_00_pPos m9t10z_00_pNeg m9t10z_00_pPosCol m9t10z_00_pNegCol
      4135 4136 11216 11218 8000 6
      48 1
      249 8 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t10z_00_pPos m9t10z_00_pNeg m9t10z_00_pPosCol m9t10z_00_pNegCol
      4135 4136 11216 11218 8000 6
      48 1
      336 32 (m9t10z_00_od6_boxes_c2 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od6_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od6_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od6_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od6_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od6_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od6_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od6_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od6_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od6_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od6_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od6_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od6_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od6_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od6_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od6_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od6_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od6_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od6_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od6_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od6_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od6_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od6_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od6_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od6_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od6_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od6_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od6_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od6_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od6_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od6_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od6_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od6_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od6_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od6_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od6_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od6_155 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od6_156 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od6_157 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od6_158 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od6_159 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od6_160 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od6_161 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od6_162 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od6_163 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od6_164 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od6_165 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od6_166 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od6_167 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od6_168 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od6_169 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od6_170 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od6_171 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od6_172 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od6_173 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od6_174 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od6_175 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od6_176 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od6_177 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od6_178 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od6_179 <|
  hr
private theorem m9t10z_00_od6_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t10z_00_pPos m9t10z_00_pNeg m9t10z_00_pPosCol m9t10z_00_pNegCol
      4135 4136 11216 11218 8000 6
      48 1
      249 8 m9t10z_00_od6_boxes_c3 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od6_180 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od6_181 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od6_182 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od6_183 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od6_184 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od6_185 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od6_186 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od6_187 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od6_188 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od6_189 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od6_190 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od6_191 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m9t10z_00_od6_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t10z_00_pPos m9t10z_00_pNeg m9t10z_00_pPosCol m9t10z_00_pNegCol
      4135 4136 11216 11218 8000 6
      48 1
      7 1 m9t10z_00_od6_boxes = true :=
  m9t10z_00_od6_ok_s0 <|
  m9t10z_00_od6_ok_s1 <|
  m9t10z_00_od6_ok_s2 <|
  m9t10z_00_od6_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
