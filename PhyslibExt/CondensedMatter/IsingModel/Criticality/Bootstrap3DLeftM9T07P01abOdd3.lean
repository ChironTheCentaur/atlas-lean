/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T07P01abCore

/-!
# Mixed Odd Chunk 3 for `[0.51525,0.5155]x[1.397,1.3975]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [3..3]` for `m9t07p_01ab` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9t07p_01ab_od3_0 :
    m9t07p_01ab_odBoxOk 3
      ⟨128, 129, 32, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9t07p_01ab_od3_1 :
    m9t07p_01ab_odBoxOk 3
      ⟨129, 130, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t07p_01ab_od3_2 :
    m9t07p_01ab_odBoxOk 3
      ⟨130, 131, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t07p_01ab_od3_3 :
    m9t07p_01ab_odBoxOk 3
      ⟨131, 133, 32, 44, 13, 4, true⟩ = true := by
  decide +kernel
private theorem m9t07p_01ab_od3_4 :
    m9t07p_01ab_odBoxOk 3
      ⟨133, 135, 32, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9t07p_01ab_od3_5 :
    m9t07p_01ab_odBoxOk 3
      ⟨135, 137, 32, 44, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m9t07p_01ab_od3_6 :
    m9t07p_01ab_odBoxOk 3
      ⟨137, 138, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t07p_01ab_od3_7 :
    m9t07p_01ab_odBoxOk 3
      ⟨138, 139, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t07p_01ab_od3_8 :
    m9t07p_01ab_odBoxOk 3
      ⟨139, 140, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t07p_01ab_od3_9 :
    m9t07p_01ab_odBoxOk 3
      ⟨140, 141, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t07p_01ab_od3_10 :
    m9t07p_01ab_odBoxOk 3
      ⟨141, 142, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t07p_01ab_od3_11 :
    m9t07p_01ab_odBoxOk 3
      ⟨142, 143, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t07p_01ab_od3_12 :
    m9t07p_01ab_odBoxOk 3
      ⟨143, 144, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9t07p_01ab_od3_13 :
    m9t07p_01ab_odBoxOk 3
      ⟨288, 289, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_01ab_od3_14 :
    m9t07p_01ab_odBoxOk 3
      ⟨289, 290, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_01ab_od3_15 :
    m9t07p_01ab_odBoxOk 3
      ⟨290, 291, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_01ab_od3_16 :
    m9t07p_01ab_odBoxOk 3
      ⟨291, 292, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_01ab_od3_17 :
    m9t07p_01ab_odBoxOk 3
      ⟨292, 293, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_01ab_od3_18 :
    m9t07p_01ab_odBoxOk 3
      ⟨293, 294, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_01ab_od3_19 :
    m9t07p_01ab_odBoxOk 3
      ⟨294, 295, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_01ab_od3_20 :
    m9t07p_01ab_odBoxOk 3
      ⟨295, 296, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_01ab_od3_21 :
    m9t07p_01ab_odBoxOk 3
      ⟨296, 297, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_01ab_od3_22 :
    m9t07p_01ab_odBoxOk 3
      ⟨297, 298, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_01ab_od3_23 :
    m9t07p_01ab_odBoxOk 3
      ⟨298, 299, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_01ab_od3_24 :
    m9t07p_01ab_odBoxOk 3
      ⟨299, 300, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_01ab_od3_25 :
    m9t07p_01ab_odBoxOk 3
      ⟨300, 301, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_01ab_od3_26 :
    m9t07p_01ab_odBoxOk 3
      ⟨301, 302, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_01ab_od3_27 :
    m9t07p_01ab_odBoxOk 3
      ⟨302, 303, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_01ab_od3_28 :
    m9t07p_01ab_odBoxOk 3
      ⟨303, 304, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_01ab_od3_29 :
    m9t07p_01ab_odBoxOk 3
      ⟨304, 305, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_01ab_od3_30 :
    m9t07p_01ab_odBoxOk 3
      ⟨305, 306, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_01ab_od3_31 :
    m9t07p_01ab_odBoxOk 3
      ⟨153, 154, 32, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_01ab_od3_32 :
    m9t07p_01ab_odBoxOk 3
      ⟨154, 155, 32, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_01ab_od3_33 :
    m9t07p_01ab_odBoxOk 3
      ⟨155, 156, 32, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_01ab_od3_34 :
    m9t07p_01ab_odBoxOk 3
      ⟨156, 157, 32, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_01ab_od3_35 :
    m9t07p_01ab_odBoxOk 3
      ⟨157, 158, 32, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_01ab_od3_36 :
    m9t07p_01ab_odBoxOk 3
      ⟨158, 159, 32, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_01ab_od3_37 :
    m9t07p_01ab_odBoxOk 3
      ⟨159, 160, 32, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_01ab_od3_38 :
    m9t07p_01ab_odBoxOk 3
      ⟨160, 161, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_01ab_od3_39 :
    m9t07p_01ab_odBoxOk 3
      ⟨161, 163, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_01ab_od3_40 :
    m9t07p_01ab_odBoxOk 3
      ⟨163, 165, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_01ab_od3_41 :
    m9t07p_01ab_odBoxOk 3
      ⟨165, 167, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_01ab_od3_42 :
    m9t07p_01ab_odBoxOk 3
      ⟨167, 169, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_01ab_od3_43 :
    m9t07p_01ab_odBoxOk 3
      ⟨169, 171, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_01ab_od3_44 :
    m9t07p_01ab_odBoxOk 3
      ⟨171, 173, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_01ab_od3_45 :
    m9t07p_01ab_odBoxOk 3
      ⟨173, 175, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_01ab_od3_46 :
    m9t07p_01ab_odBoxOk 3
      ⟨175, 177, 32, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_01ab_od3_47 :
    m9t07p_01ab_odBoxOk 3
      ⟨177, 179, 32, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_01ab_od3_48 :
    m9t07p_01ab_odBoxOk 3
      ⟨179, 181, 32, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_01ab_od3_49 :
    m9t07p_01ab_odBoxOk 3
      ⟨181, 183, 32, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_01ab_od3_50 :
    m9t07p_01ab_odBoxOk 3
      ⟨183, 187, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_01ab_od3_51 :
    m9t07p_01ab_odBoxOk 3
      ⟨187, 191, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_01ab_od3_52 :
    m9t07p_01ab_odBoxOk 3
      ⟨191, 195, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_01ab_od3_53 :
    m9t07p_01ab_odBoxOk 3
      ⟨195, 199, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_01ab_od3_54 :
    m9t07p_01ab_odBoxOk 3
      ⟨199, 203, 32, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_01ab_od3_55 :
    m9t07p_01ab_odBoxOk 3
      ⟨203, 207, 32, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_01ab_od3_56 :
    m9t07p_01ab_odBoxOk 3
      ⟨207, 211, 32, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_01ab_od3_57 :
    m9t07p_01ab_odBoxOk 3
      ⟨211, 215, 32, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_01ab_od3_58 :
    m9t07p_01ab_odBoxOk 3
      ⟨215, 219, 32, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_01ab_od3_59 :
    m9t07p_01ab_odBoxOk 3
      ⟨219, 223, 32, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_01ab_od3_60 :
    m9t07p_01ab_odBoxOk 3
      ⟨223, 227, 32, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_01ab_od3_61 :
    m9t07p_01ab_odBoxOk 3
      ⟨227, 231, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_01ab_od3_62 :
    m9t07p_01ab_odBoxOk 3
      ⟨231, 235, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_01ab_od3_63 :
    m9t07p_01ab_odBoxOk 3
      ⟨235, 239, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_01ab_od3_64 :
    m9t07p_01ab_odBoxOk 3
      ⟨239, 243, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_01ab_od3_65 :
    m9t07p_01ab_odBoxOk 3
      ⟨243, 247, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_01ab_od3_66 :
    m9t07p_01ab_odBoxOk 3
      ⟨247, 251, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_01ab_od3_67 :
    m9t07p_01ab_odBoxOk 3
      ⟨251, 255, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_01ab_od3_68 :
    m9t07p_01ab_odBoxOk 3
      ⟨255, 259, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_01ab_od3_69 :
    m9t07p_01ab_odBoxOk 3
      ⟨259, 263, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_01ab_od3_70 :
    m9t07p_01ab_odBoxOk 3
      ⟨263, 265, 32, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_01ab_od3_71 :
    m9t07p_01ab_odBoxOk 3
      ⟨265, 267, 32, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_01ab_od3_72 :
    m9t07p_01ab_odBoxOk 3
      ⟨267, 269, 32, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_01ab_od3_73 :
    m9t07p_01ab_odBoxOk 3
      ⟨269, 271, 32, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_01ab_od3_74 :
    m9t07p_01ab_odBoxOk 3
      ⟨271, 273, 32, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_01ab_od3_75 :
    m9t07p_01ab_odBoxOk 3
      ⟨273, 275, 32, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_01ab_od3_76 :
    m9t07p_01ab_odBoxOk 3
      ⟨275, 277, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_01ab_od3_77 :
    m9t07p_01ab_odBoxOk 3
      ⟨277, 279, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_01ab_od3_78 :
    m9t07p_01ab_odBoxOk 3
      ⟨279, 281, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_01ab_od3_79 :
    m9t07p_01ab_odBoxOk 3
      ⟨281, 283, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_01ab_od3_80 :
    m9t07p_01ab_odBoxOk 3
      ⟨283, 285, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_01ab_od3_81 :
    m9t07p_01ab_odBoxOk 3
      ⟨285, 287, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_01ab_od3_82 :
    m9t07p_01ab_odBoxOk 3
      ⟨287, 289, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_01ab_od3_83 :
    m9t07p_01ab_odBoxOk 3
      ⟨289, 291, 32, 39, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_01ab_od3_84 :
    m9t07p_01ab_odBoxOk 3
      ⟨291, 292, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_01ab_od3_85 :
    m9t07p_01ab_odBoxOk 3
      ⟨292, 293, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_01ab_od3_86 :
    m9t07p_01ab_odBoxOk 3
      ⟨293, 294, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_01ab_od3_87 :
    m9t07p_01ab_odBoxOk 3
      ⟨294, 295, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_01ab_od3_88 :
    m9t07p_01ab_odBoxOk 3
      ⟨295, 296, 32, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_01ab_od3_89 :
    m9t07p_01ab_odBoxOk 3
      ⟨296, 297, 32, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_01ab_od3_90 :
    m9t07p_01ab_odBoxOk 3
      ⟨297, 298, 32, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_01ab_od3_91 :
    m9t07p_01ab_odBoxOk 3
      ⟨298, 299, 32, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_01ab_od3_92 :
    m9t07p_01ab_odBoxOk 3
      ⟨299, 300, 32, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_01ab_od3_93 :
    m9t07p_01ab_odBoxOk 3
      ⟨300, 301, 32, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_01ab_od3_94 :
    m9t07p_01ab_odBoxOk 3
      ⟨301, 302, 32, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_01ab_od3_95 :
    m9t07p_01ab_odBoxOk 3
      ⟨302, 303, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_01ab_od3_96 :
    m9t07p_01ab_odBoxOk 3
      ⟨303, 304, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_01ab_od3_97 :
    m9t07p_01ab_odBoxOk 3
      ⟨304, 305, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_01ab_od3_98 :
    m9t07p_01ab_odBoxOk 3
      ⟨305, 306, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_01ab_od3_99 :
    m9t07p_01ab_odBoxOk 3
      ⟨153, 154, 16, 39, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_01ab_od3_100 :
    m9t07p_01ab_odBoxOk 3
      ⟨154, 155, 16, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_01ab_od3_101 :
    m9t07p_01ab_odBoxOk 3
      ⟨155, 156, 16, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_01ab_od3_102 :
    m9t07p_01ab_odBoxOk 3
      ⟨156, 157, 16, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_01ab_od3_103 :
    m9t07p_01ab_odBoxOk 3
      ⟨157, 158, 16, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_01ab_od3_104 :
    m9t07p_01ab_odBoxOk 3
      ⟨158, 159, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_01ab_od3_105 :
    m9t07p_01ab_odBoxOk 3
      ⟨159, 160, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_01ab_od3_106 :
    m9t07p_01ab_odBoxOk 3
      ⟨160, 161, 16, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_01ab_od3_107 :
    m9t07p_01ab_odBoxOk 3
      ⟨161, 162, 16, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_01ab_od3_108 :
    m9t07p_01ab_odBoxOk 3
      ⟨162, 163, 16, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_01ab_od3_109 :
    m9t07p_01ab_odBoxOk 3
      ⟨163, 165, 16, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_01ab_od3_110 :
    m9t07p_01ab_odBoxOk 3
      ⟨165, 167, 16, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_01ab_od3_111 :
    m9t07p_01ab_odBoxOk 3
      ⟨167, 169, 16, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_01ab_od3_112 :
    m9t07p_01ab_odBoxOk 3
      ⟨169, 171, 16, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_01ab_od3_113 :
    m9t07p_01ab_odBoxOk 3
      ⟨171, 173, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_01ab_od3_114 :
    m9t07p_01ab_odBoxOk 3
      ⟨173, 175, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_01ab_od3_115 :
    m9t07p_01ab_odBoxOk 3
      ⟨175, 177, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_01ab_od3_116 :
    m9t07p_01ab_odBoxOk 3
      ⟨177, 179, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_01ab_od3_117 :
    m9t07p_01ab_odBoxOk 3
      ⟨179, 181, 16, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_01ab_od3_118 :
    m9t07p_01ab_odBoxOk 3
      ⟨181, 183, 16, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_01ab_od3_119 :
    m9t07p_01ab_odBoxOk 3
      ⟨183, 185, 16, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_01ab_od3_120 :
    m9t07p_01ab_odBoxOk 3
      ⟨185, 189, 16, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_01ab_od3_121 :
    m9t07p_01ab_odBoxOk 3
      ⟨189, 193, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_01ab_od3_122 :
    m9t07p_01ab_odBoxOk 3
      ⟨193, 197, 16, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_01ab_od3_123 :
    m9t07p_01ab_odBoxOk 3
      ⟨197, 201, 16, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_01ab_od3_124 :
    m9t07p_01ab_odBoxOk 3
      ⟨201, 205, 16, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_01ab_od3_125 :
    m9t07p_01ab_odBoxOk 3
      ⟨205, 209, 16, 36, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_01ab_od3_126 :
    m9t07p_01ab_odBoxOk 3
      ⟨209, 213, 16, 35, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_01ab_od3_127 :
    m9t07p_01ab_odBoxOk 3
      ⟨213, 217, 16, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_01ab_od3_128 :
    m9t07p_01ab_odBoxOk 3
      ⟨217, 221, 16, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_01ab_od3_129 :
    m9t07p_01ab_odBoxOk 3
      ⟨221, 225, 16, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_01ab_od3_130 :
    m9t07p_01ab_odBoxOk 3
      ⟨225, 229, 16, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_01ab_od3_131 :
    m9t07p_01ab_odBoxOk 3
      ⟨229, 237, 16, 34, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_01ab_od3_132 :
    m9t07p_01ab_odBoxOk 3
      ⟨237, 245, 16, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_01ab_od3_133 :
    m9t07p_01ab_odBoxOk 3
      ⟨245, 253, 16, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_01ab_od3_134 :
    m9t07p_01ab_odBoxOk 3
      ⟨253, 261, 16, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_01ab_od3_135 :
    m9t07p_01ab_odBoxOk 3
      ⟨261, 269, 16, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_01ab_od3_136 :
    m9t07p_01ab_odBoxOk 3
      ⟨269, 277, 16, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_01ab_od3_137 :
    m9t07p_01ab_odBoxOk 3
      ⟨277, 285, 16, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_01ab_od3_138 :
    m9t07p_01ab_odBoxOk 3
      ⟨285, 293, 16, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_01ab_od3_139 :
    m9t07p_01ab_odBoxOk 3
      ⟨293, 301, 16, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_01ab_od3_140 :
    m9t07p_01ab_odBoxOk 3
      ⟨301, 309, 16, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_01ab_od3_141 :
    m9t07p_01ab_odBoxOk 3
      ⟨309, 317, 16, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_01ab_od3_142 :
    m9t07p_01ab_odBoxOk 3
      ⟨317, 325, 16, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_01ab_od3_143 :
    m9t07p_01ab_odBoxOk 3
      ⟨325, 333, 16, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_01ab_od3_144 :
    m9t07p_01ab_odBoxOk 3
      ⟨333, 349, 16, 28, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_01ab_od3_145 :
    m9t07p_01ab_odBoxOk 3
      ⟨349, 365, 16, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_01ab_od3_146 :
    m9t07p_01ab_odBoxOk 3
      ⟨365, 381, 16, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_01ab_od3_147 :
    m9t07p_01ab_odBoxOk 3
      ⟨381, 397, 16, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_01ab_od3_148 :
    m9t07p_01ab_odBoxOk 3
      ⟨397, 413, 16, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_01ab_od3_149 :
    m9t07p_01ab_odBoxOk 3
      ⟨413, 429, 16, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_01ab_od3_150 :
    m9t07p_01ab_odBoxOk 3
      ⟨429, 445, 16, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_01ab_od3_151 :
    m9t07p_01ab_odBoxOk 3
      ⟨445, 461, 16, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_01ab_od3_152 :
    m9t07p_01ab_odBoxOk 3
      ⟨461, 477, 16, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_01ab_od3_153 :
    m9t07p_01ab_odBoxOk 3
      ⟨477, 493, 16, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_01ab_od3_154 :
    m9t07p_01ab_odBoxOk 3
      ⟨493, 509, 16, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_01ab_od3_155 :
    m9t07p_01ab_odBoxOk 3
      ⟨509, 525, 16, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_01ab_od3_156 :
    m9t07p_01ab_odBoxOk 3
      ⟨525, 541, 16, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_01ab_od3_157 :
    m9t07p_01ab_odBoxOk 3
      ⟨541, 557, 16, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_01ab_od3_158 :
    m9t07p_01ab_odBoxOk 3
      ⟨557, 589, 16, 14, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_01ab_od3_159 :
    m9t07p_01ab_odBoxOk 3
      ⟨589, 621, 16, 12, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_01ab_od3_160 :
    m9t07p_01ab_odBoxOk 3
      ⟨621, 653, 16, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_01ab_od3_161 :
    m9t07p_01ab_odBoxOk 3
      ⟨653, 685, 16, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_01ab_od3_162 :
    m9t07p_01ab_odBoxOk 3
      ⟨685, 717, 16, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_01ab_od3_163 :
    m9t07p_01ab_odBoxOk 3
      ⟨1434, 1485, 32, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_01ab_od3_164 :
    m9t07p_01ab_odBoxOk 3
      ⟨1485, 1536, 32, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_01ab_od3_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07p_01ab_pPos m9t07p_01ab_pNeg m9t07p_01ab_pPosCol m9t07p_01ab_pNegCol
      2061 2062 5588 5590 4000 3
      48 1
      223 32 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07p_01ab_pPos m9t07p_01ab_pNeg m9t07p_01ab_pPosCol m9t07p_01ab_pNegCol
      2061 2062 5588 5590 4000 3
      48 1
      4 1 (m9t07p_01ab_od3_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_01ab_od3_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_01ab_od3_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_01ab_od3_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_01ab_od3_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_01ab_od3_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_01ab_od3_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_01ab_od3_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_01ab_od3_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_01ab_od3_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_01ab_od3_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_01ab_od3_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_01ab_od3_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_01ab_od3_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_01ab_od3_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_01ab_od3_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_01ab_od3_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_01ab_od3_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_01ab_od3_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_01ab_od3_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_01ab_od3_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_01ab_od3_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_01ab_od3_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_01ab_od3_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_01ab_od3_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_01ab_od3_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_01ab_od3_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_01ab_od3_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_01ab_od3_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_01ab_od3_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_01ab_od3_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_01ab_od3_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_01ab_od3_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_01ab_od3_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_01ab_od3_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_01ab_od3_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_01ab_od3_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_01ab_od3_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_01ab_od3_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_01ab_od3_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_01ab_od3_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_01ab_od3_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_01ab_od3_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_01ab_od3_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_01ab_od3_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_01ab_od3_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_01ab_od3_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_01ab_od3_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_01ab_od3_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_01ab_od3_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_01ab_od3_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_01ab_od3_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_01ab_od3_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_01ab_od3_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_01ab_od3_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_01ab_od3_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_01ab_od3_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_01ab_od3_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_01ab_od3_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_01ab_od3_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_01ab_od3_59 <|
  hr
private theorem m9t07p_01ab_od3_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07p_01ab_pPos m9t07p_01ab_pNeg m9t07p_01ab_pPosCol m9t07p_01ab_pNegCol
      2061 2062 5588 5590 4000 3
      48 1
      185 16 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07p_01ab_pPos m9t07p_01ab_pNeg m9t07p_01ab_pPosCol m9t07p_01ab_pNegCol
      2061 2062 5588 5590 4000 3
      48 1
      223 32 (m9t07p_01ab_od3_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_01ab_od3_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_01ab_od3_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_01ab_od3_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_01ab_od3_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_01ab_od3_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_01ab_od3_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_01ab_od3_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_01ab_od3_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_01ab_od3_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_01ab_od3_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_01ab_od3_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_01ab_od3_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_01ab_od3_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_01ab_od3_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_01ab_od3_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_01ab_od3_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_01ab_od3_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_01ab_od3_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_01ab_od3_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_01ab_od3_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_01ab_od3_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_01ab_od3_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_01ab_od3_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_01ab_od3_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_01ab_od3_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_01ab_od3_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_01ab_od3_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_01ab_od3_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_01ab_od3_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_01ab_od3_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_01ab_od3_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_01ab_od3_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_01ab_od3_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_01ab_od3_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_01ab_od3_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_01ab_od3_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_01ab_od3_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_01ab_od3_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_01ab_od3_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_01ab_od3_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_01ab_od3_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_01ab_od3_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_01ab_od3_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_01ab_od3_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_01ab_od3_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_01ab_od3_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_01ab_od3_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_01ab_od3_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_01ab_od3_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_01ab_od3_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_01ab_od3_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_01ab_od3_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_01ab_od3_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_01ab_od3_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_01ab_od3_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_01ab_od3_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_01ab_od3_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_01ab_od3_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_01ab_od3_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_01ab_od3_119 <|
  hr
private theorem m9t07p_01ab_od3_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07p_01ab_pPos m9t07p_01ab_pNeg m9t07p_01ab_pPosCol m9t07p_01ab_pNegCol
      2061 2062 5588 5590 4000 3
      48 1
      185 16 m9t07p_01ab_od3_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_01ab_od3_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_01ab_od3_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_01ab_od3_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_01ab_od3_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_01ab_od3_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_01ab_od3_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_01ab_od3_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_01ab_od3_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_01ab_od3_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_01ab_od3_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_01ab_od3_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_01ab_od3_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_01ab_od3_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_01ab_od3_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_01ab_od3_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_01ab_od3_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_01ab_od3_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_01ab_od3_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_01ab_od3_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_01ab_od3_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_01ab_od3_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_01ab_od3_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_01ab_od3_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_01ab_od3_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_01ab_od3_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_01ab_od3_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_01ab_od3_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_01ab_od3_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_01ab_od3_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_01ab_od3_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_01ab_od3_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_01ab_od3_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_01ab_od3_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_01ab_od3_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_01ab_od3_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_01ab_od3_155 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_01ab_od3_156 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_01ab_od3_157 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_01ab_od3_158 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_01ab_od3_159 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_01ab_od3_160 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_01ab_od3_161 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_01ab_od3_162 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_01ab_od3_163 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_01ab_od3_164 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m9t07p_01ab_od3_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07p_01ab_pPos m9t07p_01ab_pNeg m9t07p_01ab_pPosCol m9t07p_01ab_pNegCol
      2061 2062 5588 5590 4000 3
      48 1
      4 1 m9t07p_01ab_od3_boxes = true :=
  m9t07p_01ab_od3_ok_s0 <|
  m9t07p_01ab_od3_ok_s1 <|
  m9t07p_01ab_od3_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
