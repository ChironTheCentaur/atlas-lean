/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7Ba00bCore

/-!
# Mixed Odd Chunk 3 for `[0.512,0.5135]x[1.2925,1.295]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [3..3]` for `m7ba_00b` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m7ba_00b_od3_0 :
    m7ba_00b_odBoxOk 3
      ⟨128, 129, 32, 44, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_00b_od3_1 :
    m7ba_00b_odBoxOk 3
      ⟨129, 130, 32, 44, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_00b_od3_2 :
    m7ba_00b_odBoxOk 3
      ⟨130, 131, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_00b_od3_3 :
    m7ba_00b_odBoxOk 3
      ⟨131, 132, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_00b_od3_4 :
    m7ba_00b_odBoxOk 3
      ⟨132, 133, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_00b_od3_5 :
    m7ba_00b_odBoxOk 3
      ⟨133, 134, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_00b_od3_6 :
    m7ba_00b_odBoxOk 3
      ⟨134, 135, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_00b_od3_7 :
    m7ba_00b_odBoxOk 3
      ⟨135, 136, 32, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_00b_od3_8 :
    m7ba_00b_odBoxOk 3
      ⟨136, 137, 32, 44, 16, 4, true⟩ = true := by
  decide +kernel
private theorem m7ba_00b_od3_9 :
    m7ba_00b_odBoxOk 3
      ⟨274, 275, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_00b_od3_10 :
    m7ba_00b_odBoxOk 3
      ⟨275, 276, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_00b_od3_11 :
    m7ba_00b_odBoxOk 3
      ⟨276, 277, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_00b_od3_12 :
    m7ba_00b_odBoxOk 3
      ⟨277, 278, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_00b_od3_13 :
    m7ba_00b_odBoxOk 3
      ⟨278, 279, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_00b_od3_14 :
    m7ba_00b_odBoxOk 3
      ⟨279, 280, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_00b_od3_15 :
    m7ba_00b_odBoxOk 3
      ⟨280, 281, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_00b_od3_16 :
    m7ba_00b_odBoxOk 3
      ⟨281, 282, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_00b_od3_17 :
    m7ba_00b_odBoxOk 3
      ⟨282, 283, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_00b_od3_18 :
    m7ba_00b_odBoxOk 3
      ⟨283, 284, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_00b_od3_19 :
    m7ba_00b_odBoxOk 3
      ⟨284, 285, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_00b_od3_20 :
    m7ba_00b_odBoxOk 3
      ⟨285, 286, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_00b_od3_21 :
    m7ba_00b_odBoxOk 3
      ⟨286, 287, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_00b_od3_22 :
    m7ba_00b_odBoxOk 3
      ⟨287, 288, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_00b_od3_23 :
    m7ba_00b_odBoxOk 3
      ⟨288, 289, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_00b_od3_24 :
    m7ba_00b_odBoxOk 3
      ⟨289, 290, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_00b_od3_25 :
    m7ba_00b_odBoxOk 3
      ⟨290, 291, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_00b_od3_26 :
    m7ba_00b_odBoxOk 3
      ⟨291, 292, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_00b_od3_27 :
    m7ba_00b_odBoxOk 3
      ⟨292, 293, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_00b_od3_28 :
    m7ba_00b_odBoxOk 3
      ⟨293, 294, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_00b_od3_29 :
    m7ba_00b_odBoxOk 3
      ⟨147, 148, 32, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_00b_od3_30 :
    m7ba_00b_odBoxOk 3
      ⟨148, 149, 32, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_00b_od3_31 :
    m7ba_00b_odBoxOk 3
      ⟨149, 150, 32, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_00b_od3_32 :
    m7ba_00b_odBoxOk 3
      ⟨150, 151, 32, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_00b_od3_33 :
    m7ba_00b_odBoxOk 3
      ⟨151, 152, 32, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_00b_od3_34 :
    m7ba_00b_odBoxOk 3
      ⟨152, 153, 32, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_00b_od3_35 :
    m7ba_00b_odBoxOk 3
      ⟨153, 154, 32, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_00b_od3_36 :
    m7ba_00b_odBoxOk 3
      ⟨154, 155, 32, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_00b_od3_37 :
    m7ba_00b_odBoxOk 3
      ⟨155, 156, 32, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_00b_od3_38 :
    m7ba_00b_odBoxOk 3
      ⟨156, 157, 32, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_00b_od3_39 :
    m7ba_00b_odBoxOk 3
      ⟨157, 158, 32, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_00b_od3_40 :
    m7ba_00b_odBoxOk 3
      ⟨158, 159, 32, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_00b_od3_41 :
    m7ba_00b_odBoxOk 3
      ⟨159, 160, 32, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_00b_od3_42 :
    m7ba_00b_odBoxOk 3
      ⟨160, 161, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_00b_od3_43 :
    m7ba_00b_odBoxOk 3
      ⟨161, 162, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_00b_od3_44 :
    m7ba_00b_odBoxOk 3
      ⟨162, 163, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_00b_od3_45 :
    m7ba_00b_odBoxOk 3
      ⟨163, 165, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_00b_od3_46 :
    m7ba_00b_odBoxOk 3
      ⟨165, 167, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_00b_od3_47 :
    m7ba_00b_odBoxOk 3
      ⟨167, 169, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_00b_od3_48 :
    m7ba_00b_odBoxOk 3
      ⟨169, 171, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_00b_od3_49 :
    m7ba_00b_odBoxOk 3
      ⟨171, 173, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_00b_od3_50 :
    m7ba_00b_odBoxOk 3
      ⟨173, 175, 32, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_00b_od3_51 :
    m7ba_00b_odBoxOk 3
      ⟨175, 177, 32, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_00b_od3_52 :
    m7ba_00b_odBoxOk 3
      ⟨177, 179, 32, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_00b_od3_53 :
    m7ba_00b_odBoxOk 3
      ⟨179, 181, 32, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_00b_od3_54 :
    m7ba_00b_odBoxOk 3
      ⟨181, 183, 32, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_00b_od3_55 :
    m7ba_00b_odBoxOk 3
      ⟨183, 187, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_00b_od3_56 :
    m7ba_00b_odBoxOk 3
      ⟨187, 191, 32, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_00b_od3_57 :
    m7ba_00b_odBoxOk 3
      ⟨191, 195, 32, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_00b_od3_58 :
    m7ba_00b_odBoxOk 3
      ⟨195, 199, 32, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_00b_od3_59 :
    m7ba_00b_odBoxOk 3
      ⟨199, 203, 32, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_00b_od3_60 :
    m7ba_00b_odBoxOk 3
      ⟨203, 207, 32, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_00b_od3_61 :
    m7ba_00b_odBoxOk 3
      ⟨207, 211, 32, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_00b_od3_62 :
    m7ba_00b_odBoxOk 3
      ⟨211, 215, 32, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_00b_od3_63 :
    m7ba_00b_odBoxOk 3
      ⟨215, 219, 32, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_00b_od3_64 :
    m7ba_00b_odBoxOk 3
      ⟨219, 223, 32, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_00b_od3_65 :
    m7ba_00b_odBoxOk 3
      ⟨223, 227, 32, 42, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_00b_od3_66 :
    m7ba_00b_odBoxOk 3
      ⟨227, 235, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_00b_od3_67 :
    m7ba_00b_odBoxOk 3
      ⟨235, 243, 32, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_00b_od3_68 :
    m7ba_00b_odBoxOk 3
      ⟨243, 251, 32, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_00b_od3_69 :
    m7ba_00b_odBoxOk 3
      ⟨251, 259, 32, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_00b_od3_70 :
    m7ba_00b_odBoxOk 3
      ⟨259, 267, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_00b_od3_71 :
    m7ba_00b_odBoxOk 3
      ⟨267, 275, 32, 40, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_00b_od3_72 :
    m7ba_00b_odBoxOk 3
      ⟨275, 283, 32, 40, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_00b_od3_73 :
    m7ba_00b_odBoxOk 3
      ⟨283, 291, 32, 40, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_00b_od3_74 :
    m7ba_00b_odBoxOk 3
      ⟨291, 299, 32, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_00b_od3_75 :
    m7ba_00b_odBoxOk 3
      ⟨299, 307, 32, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_00b_od3_76 :
    m7ba_00b_odBoxOk 3
      ⟨307, 315, 32, 39, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_00b_od3_77 :
    m7ba_00b_odBoxOk 3
      ⟨315, 323, 32, 39, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_00b_od3_78 :
    m7ba_00b_odBoxOk 3
      ⟨323, 331, 32, 38, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_00b_od3_79 :
    m7ba_00b_odBoxOk 3
      ⟨331, 339, 32, 38, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_00b_od3_80 :
    m7ba_00b_odBoxOk 3
      ⟨339, 347, 32, 38, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_00b_od3_81 :
    m7ba_00b_odBoxOk 3
      ⟨347, 355, 32, 38, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_00b_od3_82 :
    m7ba_00b_odBoxOk 3
      ⟨355, 371, 32, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_00b_od3_83 :
    m7ba_00b_odBoxOk 3
      ⟨371, 387, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_00b_od3_84 :
    m7ba_00b_odBoxOk 3
      ⟨387, 403, 32, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_00b_od3_85 :
    m7ba_00b_odBoxOk 3
      ⟨403, 419, 32, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_00b_od3_86 :
    m7ba_00b_odBoxOk 3
      ⟨419, 435, 32, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_00b_od3_87 :
    m7ba_00b_odBoxOk 3
      ⟨435, 451, 32, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_00b_od3_88 :
    m7ba_00b_odBoxOk 3
      ⟨451, 467, 32, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_00b_od3_89 :
    m7ba_00b_odBoxOk 3
      ⟨467, 483, 32, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_00b_od3_90 :
    m7ba_00b_odBoxOk 3
      ⟨483, 499, 32, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_00b_od3_91 :
    m7ba_00b_odBoxOk 3
      ⟨499, 515, 32, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_00b_od3_92 :
    m7ba_00b_odBoxOk 3
      ⟨515, 531, 32, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_00b_od3_93 :
    m7ba_00b_odBoxOk 3
      ⟨531, 547, 32, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_00b_od3_94 :
    m7ba_00b_odBoxOk 3
      ⟨547, 563, 32, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_00b_od3_95 :
    m7ba_00b_odBoxOk 3
      ⟨563, 579, 32, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_00b_od3_96 :
    m7ba_00b_odBoxOk 3
      ⟨579, 595, 32, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_00b_od3_97 :
    m7ba_00b_odBoxOk 3
      ⟨595, 611, 32, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_00b_od3_98 :
    m7ba_00b_odBoxOk 3
      ⟨611, 643, 32, 29, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_00b_od3_99 :
    m7ba_00b_odBoxOk 3
      ⟨643, 675, 32, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_00b_od3_100 :
    m7ba_00b_odBoxOk 3
      ⟨675, 707, 32, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_00b_od3_101 :
    m7ba_00b_odBoxOk 3
      ⟨707, 739, 32, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_00b_od3_102 :
    m7ba_00b_odBoxOk 3
      ⟨739, 771, 32, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_00b_od3_103 :
    m7ba_00b_odBoxOk 3
      ⟨771, 803, 32, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_00b_od3_104 :
    m7ba_00b_odBoxOk 3
      ⟨803, 835, 32, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_00b_od3_105 :
    m7ba_00b_odBoxOk 3
      ⟨835, 867, 32, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_00b_od3_106 :
    m7ba_00b_odBoxOk 3
      ⟨867, 899, 32, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_00b_od3_107 :
    m7ba_00b_odBoxOk 3
      ⟨899, 931, 32, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_00b_od3_108 :
    m7ba_00b_odBoxOk 3
      ⟨931, 963, 32, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_00b_od3_109 :
    m7ba_00b_odBoxOk 3
      ⟨963, 995, 32, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_00b_od3_110 :
    m7ba_00b_odBoxOk 3
      ⟨995, 1059, 32, 17, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_00b_od3_111 :
    m7ba_00b_odBoxOk 3
      ⟨1059, 1123, 32, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_00b_od3_112 :
    m7ba_00b_odBoxOk 3
      ⟨1123, 1187, 32, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_00b_od3_113 :
    m7ba_00b_odBoxOk 3
      ⟨1187, 1251, 32, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_00b_od3_114 :
    m7ba_00b_odBoxOk 3
      ⟨1251, 1315, 32, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_00b_od3_115 :
    m7ba_00b_odBoxOk 3
      ⟨1315, 1379, 32, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_00b_od3_116 :
    m7ba_00b_odBoxOk 3
      ⟨1379, 1443, 32, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_00b_od3_117 :
    m7ba_00b_odBoxOk 3
      ⟨1443, 1536, 32, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_00b_od3_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7ba_00b_pPos m7ba_00b_pNeg m7ba_00b_pPosCol m7ba_00b_pNegCol
      1024 1027 2585 2590 2000 3
      48 1
      203 32 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7ba_00b_pPos m7ba_00b_pNeg m7ba_00b_pPosCol m7ba_00b_pNegCol
      1024 1027 2585 2590 2000 3
      48 1
      4 1 (m7ba_00b_od3_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_00b_od3_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_00b_od3_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_00b_od3_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_00b_od3_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_00b_od3_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_00b_od3_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_00b_od3_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_00b_od3_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_00b_od3_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_00b_od3_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_00b_od3_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_00b_od3_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_00b_od3_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_00b_od3_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_00b_od3_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_00b_od3_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_00b_od3_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_00b_od3_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_00b_od3_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_00b_od3_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_00b_od3_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_00b_od3_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_00b_od3_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_00b_od3_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_00b_od3_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_00b_od3_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_00b_od3_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_00b_od3_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_00b_od3_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_00b_od3_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_00b_od3_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_00b_od3_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_00b_od3_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_00b_od3_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_00b_od3_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_00b_od3_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_00b_od3_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_00b_od3_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_00b_od3_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_00b_od3_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_00b_od3_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_00b_od3_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_00b_od3_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_00b_od3_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_00b_od3_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_00b_od3_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_00b_od3_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_00b_od3_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_00b_od3_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_00b_od3_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_00b_od3_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_00b_od3_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_00b_od3_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_00b_od3_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_00b_od3_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_00b_od3_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_00b_od3_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_00b_od3_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_00b_od3_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_00b_od3_59 <|
  hr
private theorem m7ba_00b_od3_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7ba_00b_pPos m7ba_00b_pNeg m7ba_00b_pPosCol m7ba_00b_pNegCol
      1024 1027 2585 2590 2000 3
      48 1
      203 32 m7ba_00b_od3_boxes_c1 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_00b_od3_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_00b_od3_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_00b_od3_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_00b_od3_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_00b_od3_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_00b_od3_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_00b_od3_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_00b_od3_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_00b_od3_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_00b_od3_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_00b_od3_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_00b_od3_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_00b_od3_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_00b_od3_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_00b_od3_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_00b_od3_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_00b_od3_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_00b_od3_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_00b_od3_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_00b_od3_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_00b_od3_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_00b_od3_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_00b_od3_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_00b_od3_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_00b_od3_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_00b_od3_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_00b_od3_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_00b_od3_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_00b_od3_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_00b_od3_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_00b_od3_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_00b_od3_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_00b_od3_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_00b_od3_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_00b_od3_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_00b_od3_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_00b_od3_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_00b_od3_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_00b_od3_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_00b_od3_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_00b_od3_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_00b_od3_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_00b_od3_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_00b_od3_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_00b_od3_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_00b_od3_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_00b_od3_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_00b_od3_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_00b_od3_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_00b_od3_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_00b_od3_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_00b_od3_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_00b_od3_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_00b_od3_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_00b_od3_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_00b_od3_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_00b_od3_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_00b_od3_117 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m7ba_00b_od3_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7ba_00b_pPos m7ba_00b_pNeg m7ba_00b_pPosCol m7ba_00b_pNegCol
      1024 1027 2585 2590 2000 3
      48 1
      4 1 m7ba_00b_od3_boxes = true :=
  m7ba_00b_od3_ok_s0 <|
  m7ba_00b_od3_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
