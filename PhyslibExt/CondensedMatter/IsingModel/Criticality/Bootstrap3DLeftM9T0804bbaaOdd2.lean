/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T0804bbaaCore

/-!
# Mixed Odd Chunk 2 for `[0.51675,0.516875]x[1.398,1.39825]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [2..2]` for `m9t08_04bbaa` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9t08_04bbaa_od2_0 :
    m9t08_04bbaa_odBoxOk 2
      ⟨48, 49, 16, 57, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od2_1 :
    m9t08_04bbaa_odBoxOk 2
      ⟨49, 50, 16, 57, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od2_2 :
    m9t08_04bbaa_odBoxOk 2
      ⟨50, 51, 16, 57, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od2_3 :
    m9t08_04bbaa_odBoxOk 2
      ⟨51, 52, 16, 57, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od2_4 :
    m9t08_04bbaa_odBoxOk 2
      ⟨52, 53, 16, 57, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od2_5 :
    m9t08_04bbaa_odBoxOk 2
      ⟨53, 54, 16, 57, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od2_6 :
    m9t08_04bbaa_odBoxOk 2
      ⟨54, 55, 16, 57, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od2_7 :
    m9t08_04bbaa_odBoxOk 2
      ⟨55, 56, 16, 57, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od2_8 :
    m9t08_04bbaa_odBoxOk 2
      ⟨112, 113, 32, 57, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od2_9 :
    m9t08_04bbaa_odBoxOk 2
      ⟨113, 114, 32, 57, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od2_10 :
    m9t08_04bbaa_odBoxOk 2
      ⟨114, 115, 32, 57, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od2_11 :
    m9t08_04bbaa_odBoxOk 2
      ⟨115, 116, 32, 57, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od2_12 :
    m9t08_04bbaa_odBoxOk 2
      ⟨232, 233, 64, 57, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od2_13 :
    m9t08_04bbaa_odBoxOk 2
      ⟨233, 234, 64, 57, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od2_14 :
    m9t08_04bbaa_odBoxOk 2
      ⟨234, 235, 64, 57, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od2_15 :
    m9t08_04bbaa_odBoxOk 2
      ⟨235, 236, 64, 57, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od2_16 :
    m9t08_04bbaa_odBoxOk 2
      ⟨236, 237, 64, 57, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od2_17 :
    m9t08_04bbaa_odBoxOk 2
      ⟨237, 238, 64, 57, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od2_18 :
    m9t08_04bbaa_odBoxOk 2
      ⟨238, 239, 64, 57, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od2_19 :
    m9t08_04bbaa_odBoxOk 2
      ⟨239, 240, 64, 57, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od2_20 :
    m9t08_04bbaa_odBoxOk 2
      ⟨240, 241, 64, 57, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od2_21 :
    m9t08_04bbaa_odBoxOk 2
      ⟨241, 242, 64, 57, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od2_22 :
    m9t08_04bbaa_odBoxOk 2
      ⟨242, 243, 64, 57, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od2_23 :
    m9t08_04bbaa_odBoxOk 2
      ⟨243, 244, 64, 57, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od2_24 :
    m9t08_04bbaa_odBoxOk 2
      ⟨244, 245, 64, 57, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od2_25 :
    m9t08_04bbaa_odBoxOk 2
      ⟨245, 246, 64, 57, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od2_26 :
    m9t08_04bbaa_odBoxOk 2
      ⟨246, 247, 64, 57, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od2_27 :
    m9t08_04bbaa_odBoxOk 2
      ⟨247, 248, 64, 57, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od2_28 :
    m9t08_04bbaa_odBoxOk 2
      ⟨248, 249, 64, 57, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od2_29 :
    m9t08_04bbaa_odBoxOk 2
      ⟨249, 250, 64, 57, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od2_30 :
    m9t08_04bbaa_odBoxOk 2
      ⟨250, 251, 64, 57, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od2_31 :
    m9t08_04bbaa_odBoxOk 2
      ⟨251, 252, 64, 57, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od2_32 :
    m9t08_04bbaa_odBoxOk 2
      ⟨252, 253, 64, 57, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od2_33 :
    m9t08_04bbaa_odBoxOk 2
      ⟨253, 254, 64, 57, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od2_34 :
    m9t08_04bbaa_odBoxOk 2
      ⟨508, 509, 128, 57, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od2_35 :
    m9t08_04bbaa_odBoxOk 2
      ⟨509, 510, 128, 57, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od2_36 :
    m9t08_04bbaa_odBoxOk 2
      ⟨510, 511, 128, 57, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od2_37 :
    m9t08_04bbaa_odBoxOk 2
      ⟨511, 512, 128, 57, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od2_38 :
    m9t08_04bbaa_odBoxOk 2
      ⟨512, 513, 128, 56, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od2_39 :
    m9t08_04bbaa_odBoxOk 2
      ⟨513, 514, 128, 56, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od2_40 :
    m9t08_04bbaa_odBoxOk 2
      ⟨514, 515, 128, 56, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od2_41 :
    m9t08_04bbaa_odBoxOk 2
      ⟨515, 516, 128, 56, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od2_42 :
    m9t08_04bbaa_odBoxOk 2
      ⟨516, 517, 128, 56, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od2_43 :
    m9t08_04bbaa_odBoxOk 2
      ⟨517, 518, 128, 56, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od2_44 :
    m9t08_04bbaa_odBoxOk 2
      ⟨518, 519, 128, 56, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od2_45 :
    m9t08_04bbaa_odBoxOk 2
      ⟨519, 520, 128, 56, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od2_46 :
    m9t08_04bbaa_odBoxOk 2
      ⟨520, 521, 128, 56, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od2_47 :
    m9t08_04bbaa_odBoxOk 2
      ⟨521, 522, 128, 56, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od2_48 :
    m9t08_04bbaa_odBoxOk 2
      ⟨522, 523, 128, 56, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od2_49 :
    m9t08_04bbaa_odBoxOk 2
      ⟨523, 524, 128, 56, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od2_50 :
    m9t08_04bbaa_odBoxOk 2
      ⟨524, 525, 128, 56, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od2_51 :
    m9t08_04bbaa_odBoxOk 2
      ⟨525, 526, 128, 56, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od2_52 :
    m9t08_04bbaa_odBoxOk 2
      ⟨526, 527, 128, 56, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od2_53 :
    m9t08_04bbaa_odBoxOk 2
      ⟨527, 528, 128, 56, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od2_54 :
    m9t08_04bbaa_odBoxOk 2
      ⟨528, 529, 128, 56, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od2_55 :
    m9t08_04bbaa_odBoxOk 2
      ⟨529, 530, 128, 56, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od2_56 :
    m9t08_04bbaa_odBoxOk 2
      ⟨530, 531, 128, 56, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od2_57 :
    m9t08_04bbaa_odBoxOk 2
      ⟨531, 532, 128, 56, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od2_58 :
    m9t08_04bbaa_odBoxOk 2
      ⟨532, 533, 128, 56, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od2_59 :
    m9t08_04bbaa_odBoxOk 2
      ⟨533, 534, 128, 56, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od2_60 :
    m9t08_04bbaa_odBoxOk 2
      ⟨534, 535, 128, 56, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od2_61 :
    m9t08_04bbaa_odBoxOk 2
      ⟨535, 536, 128, 56, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od2_62 :
    m9t08_04bbaa_odBoxOk 2
      ⟨536, 537, 128, 56, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od2_63 :
    m9t08_04bbaa_odBoxOk 2
      ⟨537, 538, 128, 56, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od2_64 :
    m9t08_04bbaa_odBoxOk 2
      ⟨538, 539, 128, 56, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od2_65 :
    m9t08_04bbaa_odBoxOk 2
      ⟨539, 540, 128, 56, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od2_66 :
    m9t08_04bbaa_odBoxOk 2
      ⟨540, 541, 128, 56, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od2_67 :
    m9t08_04bbaa_odBoxOk 2
      ⟨541, 542, 128, 56, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od2_68 :
    m9t08_04bbaa_odBoxOk 2
      ⟨542, 543, 128, 56, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od2_69 :
    m9t08_04bbaa_odBoxOk 2
      ⟨543, 544, 128, 56, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od2_70 :
    m9t08_04bbaa_odBoxOk 2
      ⟨272, 273, 64, 56, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od2_71 :
    m9t08_04bbaa_odBoxOk 2
      ⟨273, 274, 64, 56, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od2_72 :
    m9t08_04bbaa_odBoxOk 2
      ⟨274, 275, 64, 56, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od2_73 :
    m9t08_04bbaa_odBoxOk 2
      ⟨275, 276, 64, 56, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od2_74 :
    m9t08_04bbaa_odBoxOk 2
      ⟨276, 277, 64, 56, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od2_75 :
    m9t08_04bbaa_odBoxOk 2
      ⟨277, 278, 64, 56, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od2_76 :
    m9t08_04bbaa_odBoxOk 2
      ⟨278, 279, 64, 56, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od2_77 :
    m9t08_04bbaa_odBoxOk 2
      ⟨279, 280, 64, 56, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od2_78 :
    m9t08_04bbaa_odBoxOk 2
      ⟨280, 281, 64, 56, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od2_79 :
    m9t08_04bbaa_odBoxOk 2
      ⟨281, 282, 64, 56, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od2_80 :
    m9t08_04bbaa_odBoxOk 2
      ⟨282, 283, 64, 56, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od2_81 :
    m9t08_04bbaa_odBoxOk 2
      ⟨283, 284, 64, 56, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od2_82 :
    m9t08_04bbaa_odBoxOk 2
      ⟨284, 285, 64, 56, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od2_83 :
    m9t08_04bbaa_odBoxOk 2
      ⟨285, 286, 64, 56, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od2_84 :
    m9t08_04bbaa_odBoxOk 2
      ⟨286, 287, 64, 56, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od2_85 :
    m9t08_04bbaa_odBoxOk 2
      ⟨287, 288, 64, 56, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od2_86 :
    m9t08_04bbaa_odBoxOk 2
      ⟨288, 289, 64, 56, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od2_87 :
    m9t08_04bbaa_odBoxOk 2
      ⟨289, 290, 64, 56, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od2_88 :
    m9t08_04bbaa_odBoxOk 2
      ⟨290, 291, 64, 56, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od2_89 :
    m9t08_04bbaa_odBoxOk 2
      ⟨291, 292, 64, 56, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od2_90 :
    m9t08_04bbaa_odBoxOk 2
      ⟨292, 293, 64, 56, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od2_91 :
    m9t08_04bbaa_odBoxOk 2
      ⟨293, 294, 64, 56, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od2_92 :
    m9t08_04bbaa_odBoxOk 2
      ⟨294, 295, 64, 56, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od2_93 :
    m9t08_04bbaa_odBoxOk 2
      ⟨295, 296, 64, 56, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od2_94 :
    m9t08_04bbaa_odBoxOk 2
      ⟨296, 297, 64, 56, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od2_95 :
    m9t08_04bbaa_odBoxOk 2
      ⟨297, 298, 64, 56, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od2_96 :
    m9t08_04bbaa_odBoxOk 2
      ⟨298, 299, 64, 56, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od2_97 :
    m9t08_04bbaa_odBoxOk 2
      ⟨299, 300, 64, 56, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od2_98 :
    m9t08_04bbaa_odBoxOk 2
      ⟨300, 301, 64, 56, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od2_99 :
    m9t08_04bbaa_odBoxOk 2
      ⟨301, 302, 64, 56, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od2_100 :
    m9t08_04bbaa_odBoxOk 2
      ⟨302, 303, 64, 56, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od2_101 :
    m9t08_04bbaa_odBoxOk 2
      ⟨303, 304, 64, 56, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od2_102 :
    m9t08_04bbaa_odBoxOk 2
      ⟨304, 305, 64, 56, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od2_103 :
    m9t08_04bbaa_odBoxOk 2
      ⟨305, 306, 64, 56, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od2_104 :
    m9t08_04bbaa_odBoxOk 2
      ⟨306, 307, 64, 56, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od2_105 :
    m9t08_04bbaa_odBoxOk 2
      ⟨307, 308, 64, 56, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od2_106 :
    m9t08_04bbaa_odBoxOk 2
      ⟨308, 309, 64, 56, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od2_107 :
    m9t08_04bbaa_odBoxOk 2
      ⟨309, 310, 64, 56, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od2_108 :
    m9t08_04bbaa_odBoxOk 2
      ⟨310, 311, 64, 56, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od2_109 :
    m9t08_04bbaa_odBoxOk 2
      ⟨311, 312, 64, 56, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od2_110 :
    m9t08_04bbaa_odBoxOk 2
      ⟨312, 313, 64, 56, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od2_111 :
    m9t08_04bbaa_odBoxOk 2
      ⟨313, 314, 64, 56, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od2_112 :
    m9t08_04bbaa_odBoxOk 2
      ⟨314, 315, 64, 56, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od2_113 :
    m9t08_04bbaa_odBoxOk 2
      ⟨315, 316, 64, 56, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od2_114 :
    m9t08_04bbaa_odBoxOk 2
      ⟨316, 317, 64, 56, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od2_115 :
    m9t08_04bbaa_odBoxOk 2
      ⟨317, 318, 64, 56, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od2_116 :
    m9t08_04bbaa_odBoxOk 2
      ⟨318, 319, 64, 56, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od2_117 :
    m9t08_04bbaa_odBoxOk 2
      ⟨319, 320, 64, 56, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od2_118 :
    m9t08_04bbaa_odBoxOk 2
      ⟨320, 321, 64, 55, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od2_119 :
    m9t08_04bbaa_odBoxOk 2
      ⟨321, 322, 64, 55, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od2_120 :
    m9t08_04bbaa_odBoxOk 2
      ⟨322, 323, 64, 55, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od2_121 :
    m9t08_04bbaa_odBoxOk 2
      ⟨323, 324, 64, 55, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od2_122 :
    m9t08_04bbaa_odBoxOk 2
      ⟨324, 325, 64, 55, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od2_123 :
    m9t08_04bbaa_odBoxOk 2
      ⟨325, 326, 64, 55, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od2_124 :
    m9t08_04bbaa_odBoxOk 2
      ⟨326, 327, 64, 55, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od2_125 :
    m9t08_04bbaa_odBoxOk 2
      ⟨327, 328, 64, 55, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od2_126 :
    m9t08_04bbaa_odBoxOk 2
      ⟨328, 329, 64, 55, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od2_127 :
    m9t08_04bbaa_odBoxOk 2
      ⟨329, 330, 64, 55, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od2_128 :
    m9t08_04bbaa_odBoxOk 2
      ⟨330, 331, 64, 55, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od2_129 :
    m9t08_04bbaa_odBoxOk 2
      ⟨331, 332, 64, 55, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od2_130 :
    m9t08_04bbaa_odBoxOk 2
      ⟨332, 333, 64, 55, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od2_131 :
    m9t08_04bbaa_odBoxOk 2
      ⟨333, 334, 64, 55, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od2_132 :
    m9t08_04bbaa_odBoxOk 2
      ⟨334, 335, 64, 55, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od2_133 :
    m9t08_04bbaa_odBoxOk 2
      ⟨335, 336, 64, 55, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od2_134 :
    m9t08_04bbaa_odBoxOk 2
      ⟨336, 337, 64, 55, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od2_135 :
    m9t08_04bbaa_odBoxOk 2
      ⟨674, 675, 128, 55, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od2_136 :
    m9t08_04bbaa_odBoxOk 2
      ⟨675, 676, 128, 55, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od2_137 :
    m9t08_04bbaa_odBoxOk 2
      ⟨676, 677, 128, 55, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od2_138 :
    m9t08_04bbaa_odBoxOk 2
      ⟨677, 678, 128, 55, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od2_139 :
    m9t08_04bbaa_odBoxOk 2
      ⟨678, 679, 128, 55, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od2_140 :
    m9t08_04bbaa_odBoxOk 2
      ⟨679, 680, 128, 55, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od2_141 :
    m9t08_04bbaa_odBoxOk 2
      ⟨680, 681, 128, 55, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od2_142 :
    m9t08_04bbaa_odBoxOk 2
      ⟨681, 682, 128, 55, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od2_143 :
    m9t08_04bbaa_odBoxOk 2
      ⟨682, 683, 128, 55, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od2_144 :
    m9t08_04bbaa_odBoxOk 2
      ⟨683, 684, 128, 55, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od2_145 :
    m9t08_04bbaa_odBoxOk 2
      ⟨684, 685, 128, 55, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od2_146 :
    m9t08_04bbaa_odBoxOk 2
      ⟨685, 686, 128, 55, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od2_147 :
    m9t08_04bbaa_odBoxOk 2
      ⟨686, 687, 128, 55, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od2_148 :
    m9t08_04bbaa_odBoxOk 2
      ⟨687, 688, 128, 55, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od2_149 :
    m9t08_04bbaa_odBoxOk 2
      ⟨688, 689, 128, 55, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od2_150 :
    m9t08_04bbaa_odBoxOk 2
      ⟨689, 690, 128, 55, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od2_151 :
    m9t08_04bbaa_odBoxOk 2
      ⟨690, 691, 128, 55, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od2_152 :
    m9t08_04bbaa_odBoxOk 2
      ⟨691, 692, 128, 55, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od2_153 :
    m9t08_04bbaa_odBoxOk 2
      ⟨692, 693, 128, 55, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od2_154 :
    m9t08_04bbaa_odBoxOk 2
      ⟨693, 694, 128, 55, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od2_155 :
    m9t08_04bbaa_odBoxOk 2
      ⟨694, 695, 128, 55, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od2_156 :
    m9t08_04bbaa_odBoxOk 2
      ⟨695, 696, 128, 55, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od2_157 :
    m9t08_04bbaa_odBoxOk 2
      ⟨696, 697, 128, 55, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od2_158 :
    m9t08_04bbaa_odBoxOk 2
      ⟨697, 698, 128, 55, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od2_159 :
    m9t08_04bbaa_odBoxOk 2
      ⟨349, 350, 64, 55, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od2_160 :
    m9t08_04bbaa_odBoxOk 2
      ⟨350, 351, 64, 55, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od2_161 :
    m9t08_04bbaa_odBoxOk 2
      ⟨351, 352, 64, 55, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od2_162 :
    m9t08_04bbaa_odBoxOk 2
      ⟨352, 353, 64, 55, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od2_163 :
    m9t08_04bbaa_odBoxOk 2
      ⟨353, 354, 64, 55, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od2_164 :
    m9t08_04bbaa_odBoxOk 2
      ⟨354, 355, 64, 55, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od2_165 :
    m9t08_04bbaa_odBoxOk 2
      ⟨355, 356, 64, 55, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od2_166 :
    m9t08_04bbaa_odBoxOk 2
      ⟨356, 357, 64, 55, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od2_167 :
    m9t08_04bbaa_odBoxOk 2
      ⟨357, 358, 64, 55, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od2_168 :
    m9t08_04bbaa_odBoxOk 2
      ⟨358, 359, 64, 55, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od2_169 :
    m9t08_04bbaa_odBoxOk 2
      ⟨359, 360, 64, 55, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od2_170 :
    m9t08_04bbaa_odBoxOk 2
      ⟨360, 361, 64, 55, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od2_171 :
    m9t08_04bbaa_odBoxOk 2
      ⟨361, 362, 64, 55, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od2_172 :
    m9t08_04bbaa_odBoxOk 2
      ⟨362, 363, 64, 55, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od2_173 :
    m9t08_04bbaa_odBoxOk 2
      ⟨363, 364, 64, 55, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od2_174 :
    m9t08_04bbaa_odBoxOk 2
      ⟨364, 365, 64, 55, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od2_175 :
    m9t08_04bbaa_odBoxOk 2
      ⟨365, 366, 64, 55, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od2_176 :
    m9t08_04bbaa_odBoxOk 2
      ⟨366, 367, 64, 55, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od2_177 :
    m9t08_04bbaa_odBoxOk 2
      ⟨367, 368, 64, 55, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od2_178 :
    m9t08_04bbaa_odBoxOk 2
      ⟨368, 369, 64, 55, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od2_179 :
    m9t08_04bbaa_odBoxOk 2
      ⟨369, 370, 64, 55, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od2_180 :
    m9t08_04bbaa_odBoxOk 2
      ⟨370, 371, 64, 55, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od2_181 :
    m9t08_04bbaa_odBoxOk 2
      ⟨371, 372, 64, 55, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od2_182 :
    m9t08_04bbaa_odBoxOk 2
      ⟨372, 373, 64, 55, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od2_183 :
    m9t08_04bbaa_odBoxOk 2
      ⟨373, 374, 64, 55, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od2_184 :
    m9t08_04bbaa_odBoxOk 2
      ⟨374, 375, 64, 55, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od2_185 :
    m9t08_04bbaa_odBoxOk 2
      ⟨375, 377, 64, 55, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od2_186 :
    m9t08_04bbaa_odBoxOk 2
      ⟨377, 379, 64, 55, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od2_187 :
    m9t08_04bbaa_odBoxOk 2
      ⟨379, 381, 64, 55, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od2_188 :
    m9t08_04bbaa_odBoxOk 2
      ⟨381, 383, 64, 55, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od2_189 :
    m9t08_04bbaa_odBoxOk 2
      ⟨383, 385, 64, 55, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od2_190 :
    m9t08_04bbaa_odBoxOk 2
      ⟨385, 387, 64, 54, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od2_191 :
    m9t08_04bbaa_odBoxOk 2
      ⟨387, 389, 64, 54, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od2_192 :
    m9t08_04bbaa_odBoxOk 2
      ⟨389, 391, 64, 54, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od2_193 :
    m9t08_04bbaa_odBoxOk 2
      ⟨391, 393, 64, 54, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od2_194 :
    m9t08_04bbaa_odBoxOk 2
      ⟨393, 395, 64, 54, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od2_195 :
    m9t08_04bbaa_odBoxOk 2
      ⟨395, 397, 64, 54, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od2_196 :
    m9t08_04bbaa_odBoxOk 2
      ⟨397, 399, 64, 54, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od2_197 :
    m9t08_04bbaa_odBoxOk 2
      ⟨399, 401, 64, 54, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od2_198 :
    m9t08_04bbaa_odBoxOk 2
      ⟨401, 403, 64, 54, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od2_199 :
    m9t08_04bbaa_odBoxOk 2
      ⟨403, 405, 64, 54, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od2_200 :
    m9t08_04bbaa_odBoxOk 2
      ⟨405, 407, 64, 54, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od2_201 :
    m9t08_04bbaa_odBoxOk 2
      ⟨407, 409, 64, 54, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od2_202 :
    m9t08_04bbaa_odBoxOk 2
      ⟨409, 411, 64, 54, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od2_203 :
    m9t08_04bbaa_odBoxOk 2
      ⟨411, 413, 64, 54, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od2_204 :
    m9t08_04bbaa_odBoxOk 2
      ⟨413, 415, 64, 54, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od2_205 :
    m9t08_04bbaa_odBoxOk 2
      ⟨415, 417, 64, 54, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od2_206 :
    m9t08_04bbaa_odBoxOk 2
      ⟨417, 419, 64, 54, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od2_207 :
    m9t08_04bbaa_odBoxOk 2
      ⟨419, 421, 64, 54, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od2_208 :
    m9t08_04bbaa_odBoxOk 2
      ⟨421, 423, 64, 54, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od2_209 :
    m9t08_04bbaa_odBoxOk 2
      ⟨423, 425, 64, 54, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od2_210 :
    m9t08_04bbaa_odBoxOk 2
      ⟨425, 427, 64, 54, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od2_211 :
    m9t08_04bbaa_odBoxOk 2
      ⟨427, 429, 64, 54, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od2_212 :
    m9t08_04bbaa_odBoxOk 2
      ⟨429, 431, 64, 54, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od2_213 :
    m9t08_04bbaa_odBoxOk 2
      ⟨431, 435, 64, 54, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od2_214 :
    m9t08_04bbaa_odBoxOk 2
      ⟨435, 439, 64, 54, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od2_215 :
    m9t08_04bbaa_odBoxOk 2
      ⟨439, 443, 64, 54, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od2_216 :
    m9t08_04bbaa_odBoxOk 2
      ⟨443, 447, 64, 54, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od2_217 :
    m9t08_04bbaa_odBoxOk 2
      ⟨447, 451, 64, 54, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od2_218 :
    m9t08_04bbaa_odBoxOk 2
      ⟨451, 455, 64, 53, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od2_219 :
    m9t08_04bbaa_odBoxOk 2
      ⟨455, 459, 64, 53, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od2_220 :
    m9t08_04bbaa_odBoxOk 2
      ⟨459, 463, 64, 53, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od2_221 :
    m9t08_04bbaa_odBoxOk 2
      ⟨463, 467, 64, 53, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od2_222 :
    m9t08_04bbaa_odBoxOk 2
      ⟨467, 471, 64, 53, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od2_223 :
    m9t08_04bbaa_odBoxOk 2
      ⟨471, 475, 64, 53, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od2_224 :
    m9t08_04bbaa_odBoxOk 2
      ⟨475, 479, 64, 53, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od2_225 :
    m9t08_04bbaa_odBoxOk 2
      ⟨479, 483, 64, 53, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od2_226 :
    m9t08_04bbaa_odBoxOk 2
      ⟨483, 487, 64, 53, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od2_227 :
    m9t08_04bbaa_odBoxOk 2
      ⟨487, 491, 64, 53, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od2_228 :
    m9t08_04bbaa_odBoxOk 2
      ⟨491, 495, 64, 53, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od2_229 :
    m9t08_04bbaa_odBoxOk 2
      ⟨495, 499, 64, 53, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od2_230 :
    m9t08_04bbaa_odBoxOk 2
      ⟨499, 503, 64, 53, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od2_231 :
    m9t08_04bbaa_odBoxOk 2
      ⟨503, 507, 64, 53, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od2_232 :
    m9t08_04bbaa_odBoxOk 2
      ⟨507, 511, 64, 53, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od2_233 :
    m9t08_04bbaa_odBoxOk 2
      ⟨511, 515, 64, 53, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od2_234 :
    m9t08_04bbaa_odBoxOk 2
      ⟨515, 519, 64, 52, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od2_235 :
    m9t08_04bbaa_odBoxOk 2
      ⟨519, 523, 64, 52, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od2_236 :
    m9t08_04bbaa_odBoxOk 2
      ⟨523, 527, 64, 52, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od2_237 :
    m9t08_04bbaa_odBoxOk 2
      ⟨527, 531, 64, 52, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od2_238 :
    m9t08_04bbaa_odBoxOk 2
      ⟨531, 535, 64, 52, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od2_239 :
    m9t08_04bbaa_odBoxOk 2
      ⟨535, 543, 64, 52, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od2_240 :
    m9t08_04bbaa_odBoxOk 2
      ⟨543, 551, 64, 52, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od2_241 :
    m9t08_04bbaa_odBoxOk 2
      ⟨551, 559, 64, 52, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od2_242 :
    m9t08_04bbaa_odBoxOk 2
      ⟨559, 567, 64, 52, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od2_243 :
    m9t08_04bbaa_odBoxOk 2
      ⟨567, 575, 64, 52, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od2_244 :
    m9t08_04bbaa_odBoxOk 2
      ⟨575, 583, 64, 52, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od2_245 :
    m9t08_04bbaa_odBoxOk 2
      ⟨583, 591, 64, 51, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od2_246 :
    m9t08_04bbaa_odBoxOk 2
      ⟨591, 599, 64, 51, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od2_247 :
    m9t08_04bbaa_odBoxOk 2
      ⟨599, 607, 64, 51, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od2_248 :
    m9t08_04bbaa_odBoxOk 2
      ⟨607, 615, 64, 51, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od2_249 :
    m9t08_04bbaa_odBoxOk 2
      ⟨615, 623, 64, 51, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od2_250 :
    m9t08_04bbaa_odBoxOk 2
      ⟨623, 631, 64, 51, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od2_251 :
    m9t08_04bbaa_odBoxOk 2
      ⟨631, 639, 64, 51, 10, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od2_252 :
    m9t08_04bbaa_odBoxOk 2
      ⟨639, 647, 64, 51, 9, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od2_253 :
    m9t08_04bbaa_odBoxOk 2
      ⟨647, 655, 64, 50, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od2_254 :
    m9t08_04bbaa_odBoxOk 2
      ⟨655, 663, 64, 50, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od2_255 :
    m9t08_04bbaa_odBoxOk 2
      ⟨663, 671, 64, 50, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od2_256 :
    m9t08_04bbaa_odBoxOk 2
      ⟨671, 679, 64, 50, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od2_257 :
    m9t08_04bbaa_odBoxOk 2
      ⟨679, 687, 64, 50, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od2_258 :
    m9t08_04bbaa_odBoxOk 2
      ⟨687, 703, 64, 50, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od2_259 :
    m9t08_04bbaa_odBoxOk 2
      ⟨703, 719, 64, 50, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od2_260 :
    m9t08_04bbaa_odBoxOk 2
      ⟨719, 735, 64, 49, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od2_261 :
    m9t08_04bbaa_odBoxOk 2
      ⟨735, 751, 64, 49, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od2_262 :
    m9t08_04bbaa_odBoxOk 2
      ⟨751, 767, 64, 49, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od2_263 :
    m9t08_04bbaa_odBoxOk 2
      ⟨767, 783, 64, 49, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od2_264 :
    m9t08_04bbaa_odBoxOk 2
      ⟨783, 799, 64, 48, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od2_265 :
    m9t08_04bbaa_odBoxOk 2
      ⟨799, 815, 64, 48, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od2_266 :
    m9t08_04bbaa_odBoxOk 2
      ⟨815, 831, 64, 48, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od2_267 :
    m9t08_04bbaa_odBoxOk 2
      ⟨831, 847, 64, 48, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od2_268 :
    m9t08_04bbaa_odBoxOk 2
      ⟨847, 863, 64, 47, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od2_269 :
    m9t08_04bbaa_odBoxOk 2
      ⟨863, 879, 64, 47, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od2_270 :
    m9t08_04bbaa_odBoxOk 2
      ⟨879, 895, 64, 47, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od2_271 :
    m9t08_04bbaa_odBoxOk 2
      ⟨895, 911, 64, 47, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od2_272 :
    m9t08_04bbaa_odBoxOk 2
      ⟨911, 927, 64, 46, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od2_273 :
    m9t08_04bbaa_odBoxOk 2
      ⟨927, 943, 64, 46, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od2_274 :
    m9t08_04bbaa_odBoxOk 2
      ⟨943, 959, 64, 46, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od2_275 :
    m9t08_04bbaa_odBoxOk 2
      ⟨959, 975, 64, 46, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od2_276 :
    m9t08_04bbaa_odBoxOk 2
      ⟨975, 1007, 64, 45, 9, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od2_277 :
    m9t08_04bbaa_odBoxOk 2
      ⟨1007, 1039, 64, 45, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od2_278 :
    m9t08_04bbaa_odBoxOk 2
      ⟨1039, 1071, 64, 44, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od2_279 :
    m9t08_04bbaa_odBoxOk 2
      ⟨1071, 1103, 64, 44, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od2_280 :
    m9t08_04bbaa_odBoxOk 2
      ⟨1103, 1135, 64, 43, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od2_281 :
    m9t08_04bbaa_odBoxOk 2
      ⟨1135, 1167, 64, 43, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od2_282 :
    m9t08_04bbaa_odBoxOk 2
      ⟨1167, 1199, 64, 42, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od2_283 :
    m9t08_04bbaa_odBoxOk 2
      ⟨1199, 1231, 64, 42, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od2_284 :
    m9t08_04bbaa_odBoxOk 2
      ⟨1231, 1263, 64, 41, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od2_285 :
    m9t08_04bbaa_odBoxOk 2
      ⟨1263, 1295, 64, 41, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od2_286 :
    m9t08_04bbaa_odBoxOk 2
      ⟨1295, 1327, 64, 40, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od2_287 :
    m9t08_04bbaa_odBoxOk 2
      ⟨1327, 1359, 64, 40, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od2_288 :
    m9t08_04bbaa_odBoxOk 2
      ⟨1359, 1391, 64, 39, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od2_289 :
    m9t08_04bbaa_odBoxOk 2
      ⟨1391, 1423, 64, 39, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od2_290 :
    m9t08_04bbaa_odBoxOk 2
      ⟨1423, 1455, 64, 38, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od2_291 :
    m9t08_04bbaa_odBoxOk 2
      ⟨1455, 1487, 64, 38, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od2_292 :
    m9t08_04bbaa_odBoxOk 2
      ⟨1487, 1519, 64, 37, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od2_293 :
    m9t08_04bbaa_odBoxOk 2
      ⟨1519, 1583, 64, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od2_294 :
    m9t08_04bbaa_odBoxOk 2
      ⟨1583, 1647, 64, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od2_295 :
    m9t08_04bbaa_odBoxOk 2
      ⟨1647, 1711, 64, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od2_296 :
    m9t08_04bbaa_odBoxOk 2
      ⟨1711, 1775, 64, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od2_297 :
    m9t08_04bbaa_odBoxOk 2
      ⟨1775, 1839, 64, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od2_298 :
    m9t08_04bbaa_odBoxOk 2
      ⟨1839, 1903, 64, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od2_299 :
    m9t08_04bbaa_odBoxOk 2
      ⟨1903, 1967, 64, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od2_300 :
    m9t08_04bbaa_odBoxOk 2
      ⟨1967, 2031, 64, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od2_301 :
    m9t08_04bbaa_odBoxOk 2
      ⟨2031, 2095, 64, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od2_302 :
    m9t08_04bbaa_odBoxOk 2
      ⟨2095, 2159, 64, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od2_303 :
    m9t08_04bbaa_odBoxOk 2
      ⟨2159, 2223, 64, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od2_304 :
    m9t08_04bbaa_odBoxOk 2
      ⟨2223, 2287, 64, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od2_305 :
    m9t08_04bbaa_odBoxOk 2
      ⟨2287, 2351, 64, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od2_306 :
    m9t08_04bbaa_odBoxOk 2
      ⟨2351, 2415, 64, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od2_307 :
    m9t08_04bbaa_odBoxOk 2
      ⟨2415, 2479, 64, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od2_308 :
    m9t08_04bbaa_odBoxOk 2
      ⟨2479, 2543, 64, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od2_309 :
    m9t08_04bbaa_odBoxOk 2
      ⟨2543, 2607, 64, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od2_310 :
    m9t08_04bbaa_odBoxOk 2
      ⟨2607, 2671, 64, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od2_311 :
    m9t08_04bbaa_odBoxOk 2
      ⟨2671, 2799, 64, 19, 9, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od2_312 :
    m9t08_04bbaa_odBoxOk 2
      ⟨2799, 2927, 64, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od2_313 :
    m9t08_04bbaa_odBoxOk 2
      ⟨2927, 3055, 64, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od2_314 :
    m9t08_04bbaa_odBoxOk 2
      ⟨3055, 3183, 64, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od2_315 :
    m9t08_04bbaa_odBoxOk 2
      ⟨3183, 3311, 64, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od2_316 :
    m9t08_04bbaa_odBoxOk 2
      ⟨3311, 3439, 64, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od2_317 :
    m9t08_04bbaa_odBoxOk 2
      ⟨3439, 3567, 64, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od2_318 :
    m9t08_04bbaa_odBoxOk 2
      ⟨3567, 3695, 64, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od2_319 :
    m9t08_04bbaa_odBoxOk 2
      ⟨3695, 3840, 64, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od2_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_04bbaa_pPos m9t08_04bbaa_pNeg m9t08_04bbaa_pPosCol m9t08_04bbaa_pNegCol
      4134 4135 11184 11186 8000 2
      60 1
      534 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_04bbaa_pPos m9t08_04bbaa_pNeg m9t08_04bbaa_pPosCol m9t08_04bbaa_pNegCol
      4134 4135 11184 11186 8000 2
      60 1
      3 1 (m9t08_04bbaa_od2_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od2_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od2_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od2_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od2_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od2_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od2_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od2_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od2_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od2_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od2_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od2_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od2_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od2_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od2_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od2_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od2_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od2_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od2_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od2_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od2_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od2_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od2_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od2_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od2_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od2_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od2_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od2_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od2_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od2_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od2_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od2_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od2_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od2_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od2_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od2_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od2_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od2_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od2_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od2_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od2_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od2_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od2_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od2_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od2_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od2_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od2_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od2_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od2_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od2_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od2_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od2_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od2_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od2_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od2_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od2_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od2_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od2_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od2_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od2_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od2_59 <|
  hr
private theorem m9t08_04bbaa_od2_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_04bbaa_pPos m9t08_04bbaa_pNeg m9t08_04bbaa_pPosCol m9t08_04bbaa_pNegCol
      4134 4135 11184 11186 8000 2
      60 1
      322 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_04bbaa_pPos m9t08_04bbaa_pNeg m9t08_04bbaa_pPosCol m9t08_04bbaa_pNegCol
      4134 4135 11184 11186 8000 2
      60 1
      534 128 (m9t08_04bbaa_od2_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od2_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od2_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od2_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od2_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od2_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od2_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od2_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od2_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od2_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od2_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od2_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od2_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od2_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od2_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od2_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od2_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od2_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od2_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od2_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od2_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od2_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od2_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od2_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od2_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od2_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od2_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od2_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od2_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od2_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od2_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od2_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od2_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od2_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od2_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od2_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od2_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od2_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od2_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od2_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od2_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od2_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od2_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od2_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od2_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od2_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od2_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od2_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od2_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od2_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od2_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od2_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od2_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od2_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od2_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od2_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od2_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od2_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od2_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od2_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od2_119 <|
  hr
private theorem m9t08_04bbaa_od2_ok_s2 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_04bbaa_pPos m9t08_04bbaa_pNeg m9t08_04bbaa_pPosCol m9t08_04bbaa_pNegCol
      4134 4135 11184 11186 8000 2
      60 1
      370 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_04bbaa_pPos m9t08_04bbaa_pNeg m9t08_04bbaa_pPosCol m9t08_04bbaa_pNegCol
      4134 4135 11184 11186 8000 2
      60 1
      322 64 (m9t08_04bbaa_od2_boxes_c2 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od2_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od2_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od2_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od2_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od2_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od2_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od2_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od2_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od2_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od2_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od2_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od2_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od2_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od2_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od2_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od2_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od2_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od2_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od2_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od2_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od2_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od2_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od2_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od2_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od2_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od2_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od2_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od2_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od2_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od2_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od2_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od2_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od2_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od2_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od2_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od2_155 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od2_156 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od2_157 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od2_158 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od2_159 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od2_160 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od2_161 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od2_162 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od2_163 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od2_164 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od2_165 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od2_166 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od2_167 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od2_168 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od2_169 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od2_170 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od2_171 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od2_172 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od2_173 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od2_174 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od2_175 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od2_176 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od2_177 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od2_178 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od2_179 <|
  hr
private theorem m9t08_04bbaa_od2_ok_s3 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_04bbaa_pPos m9t08_04bbaa_pNeg m9t08_04bbaa_pPosCol m9t08_04bbaa_pNegCol
      4134 4135 11184 11186 8000 2
      60 1
      543 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_04bbaa_pPos m9t08_04bbaa_pNeg m9t08_04bbaa_pPosCol m9t08_04bbaa_pNegCol
      4134 4135 11184 11186 8000 2
      60 1
      370 64 (m9t08_04bbaa_od2_boxes_c3 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od2_180 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od2_181 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od2_182 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od2_183 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od2_184 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od2_185 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od2_186 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od2_187 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od2_188 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od2_189 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od2_190 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od2_191 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od2_192 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od2_193 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od2_194 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od2_195 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od2_196 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od2_197 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od2_198 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od2_199 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od2_200 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od2_201 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od2_202 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od2_203 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od2_204 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od2_205 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od2_206 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od2_207 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od2_208 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od2_209 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od2_210 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od2_211 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od2_212 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od2_213 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od2_214 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od2_215 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od2_216 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od2_217 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od2_218 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od2_219 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od2_220 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od2_221 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od2_222 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od2_223 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od2_224 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od2_225 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od2_226 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od2_227 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od2_228 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od2_229 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od2_230 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od2_231 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od2_232 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od2_233 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od2_234 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od2_235 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od2_236 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od2_237 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od2_238 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od2_239 <|
  hr
private theorem m9t08_04bbaa_od2_ok_s4 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_04bbaa_pPos m9t08_04bbaa_pNeg m9t08_04bbaa_pPosCol m9t08_04bbaa_pNegCol
      4134 4135 11184 11186 8000 2
      60 1
      1967 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_04bbaa_pPos m9t08_04bbaa_pNeg m9t08_04bbaa_pPosCol m9t08_04bbaa_pNegCol
      4134 4135 11184 11186 8000 2
      60 1
      543 64 (m9t08_04bbaa_od2_boxes_c4 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od2_240 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od2_241 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od2_242 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od2_243 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od2_244 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od2_245 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od2_246 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od2_247 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od2_248 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od2_249 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od2_250 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od2_251 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od2_252 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od2_253 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od2_254 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od2_255 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od2_256 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od2_257 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od2_258 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od2_259 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od2_260 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od2_261 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od2_262 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od2_263 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od2_264 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od2_265 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od2_266 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od2_267 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od2_268 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od2_269 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od2_270 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od2_271 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od2_272 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od2_273 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od2_274 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od2_275 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od2_276 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od2_277 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od2_278 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od2_279 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od2_280 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od2_281 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od2_282 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od2_283 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od2_284 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od2_285 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od2_286 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od2_287 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od2_288 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od2_289 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od2_290 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od2_291 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od2_292 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od2_293 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od2_294 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od2_295 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od2_296 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od2_297 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od2_298 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od2_299 <|
  hr
private theorem m9t08_04bbaa_od2_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_04bbaa_pPos m9t08_04bbaa_pNeg m9t08_04bbaa_pPosCol m9t08_04bbaa_pNegCol
      4134 4135 11184 11186 8000 2
      60 1
      1967 64 m9t08_04bbaa_od2_boxes_c5 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od2_300 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od2_301 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od2_302 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od2_303 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od2_304 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od2_305 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od2_306 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od2_307 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od2_308 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od2_309 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od2_310 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od2_311 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od2_312 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od2_313 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od2_314 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od2_315 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od2_316 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od2_317 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od2_318 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od2_319 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m9t08_04bbaa_od2_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_04bbaa_pPos m9t08_04bbaa_pNeg m9t08_04bbaa_pPosCol m9t08_04bbaa_pNegCol
      4134 4135 11184 11186 8000 2
      60 1
      3 1 m9t08_04bbaa_od2_boxes = true :=
  m9t08_04bbaa_od2_ok_s0 <|
  m9t08_04bbaa_od2_ok_s1 <|
  m9t08_04bbaa_od2_ok_s2 <|
  m9t08_04bbaa_od2_ok_s3 <|
  m9t08_04bbaa_od2_ok_s4 <|
  m9t08_04bbaa_od2_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
