/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7Ba16bbbCore

/-!
# Mixed Odd Chunk 3 for `[0.51425,0.515]x[1.32875,1.33]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [3..3]` for `m7ba_16bbb` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m7ba_16bbb_od3_0 :
    m7ba_16bbb_odBoxOk 3
      ⟨64, 65, 16, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_16bbb_od3_1 :
    m7ba_16bbb_odBoxOk 3
      ⟨65, 66, 16, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_16bbb_od3_2 :
    m7ba_16bbb_odBoxOk 3
      ⟨66, 67, 16, 44, 13, 4, true⟩ = true := by
  decide +kernel
private theorem m7ba_16bbb_od3_3 :
    m7ba_16bbb_odBoxOk 3
      ⟨134, 135, 32, 44, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_16bbb_od3_4 :
    m7ba_16bbb_odBoxOk 3
      ⟨135, 136, 32, 44, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_16bbb_od3_5 :
    m7ba_16bbb_odBoxOk 3
      ⟨136, 137, 32, 44, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_16bbb_od3_6 :
    m7ba_16bbb_odBoxOk 3
      ⟨137, 138, 32, 44, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_16bbb_od3_7 :
    m7ba_16bbb_odBoxOk 3
      ⟨138, 139, 32, 44, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_16bbb_od3_8 :
    m7ba_16bbb_odBoxOk 3
      ⟨139, 140, 32, 44, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_16bbb_od3_9 :
    m7ba_16bbb_odBoxOk 3
      ⟨140, 141, 32, 44, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_16bbb_od3_10 :
    m7ba_16bbb_odBoxOk 3
      ⟨141, 142, 32, 44, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_16bbb_od3_11 :
    m7ba_16bbb_odBoxOk 3
      ⟨142, 143, 32, 44, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_16bbb_od3_12 :
    m7ba_16bbb_odBoxOk 3
      ⟨143, 144, 32, 44, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_16bbb_od3_13 :
    m7ba_16bbb_odBoxOk 3
      ⟨144, 145, 32, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_16bbb_od3_14 :
    m7ba_16bbb_odBoxOk 3
      ⟨145, 146, 32, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_16bbb_od3_15 :
    m7ba_16bbb_odBoxOk 3
      ⟨146, 147, 32, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_16bbb_od3_16 :
    m7ba_16bbb_odBoxOk 3
      ⟨147, 148, 32, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_16bbb_od3_17 :
    m7ba_16bbb_odBoxOk 3
      ⟨148, 149, 32, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_16bbb_od3_18 :
    m7ba_16bbb_odBoxOk 3
      ⟨149, 150, 32, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_16bbb_od3_19 :
    m7ba_16bbb_odBoxOk 3
      ⟨150, 151, 32, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_16bbb_od3_20 :
    m7ba_16bbb_odBoxOk 3
      ⟨151, 152, 32, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_16bbb_od3_21 :
    m7ba_16bbb_odBoxOk 3
      ⟨152, 153, 32, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_16bbb_od3_22 :
    m7ba_16bbb_odBoxOk 3
      ⟨153, 154, 32, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_16bbb_od3_23 :
    m7ba_16bbb_odBoxOk 3
      ⟨154, 155, 32, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_16bbb_od3_24 :
    m7ba_16bbb_odBoxOk 3
      ⟨310, 311, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_16bbb_od3_25 :
    m7ba_16bbb_odBoxOk 3
      ⟨311, 312, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_16bbb_od3_26 :
    m7ba_16bbb_odBoxOk 3
      ⟨312, 313, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_16bbb_od3_27 :
    m7ba_16bbb_odBoxOk 3
      ⟨313, 314, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_16bbb_od3_28 :
    m7ba_16bbb_odBoxOk 3
      ⟨314, 315, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_16bbb_od3_29 :
    m7ba_16bbb_odBoxOk 3
      ⟨315, 316, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_16bbb_od3_30 :
    m7ba_16bbb_odBoxOk 3
      ⟨316, 317, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_16bbb_od3_31 :
    m7ba_16bbb_odBoxOk 3
      ⟨317, 318, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_16bbb_od3_32 :
    m7ba_16bbb_odBoxOk 3
      ⟨318, 319, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_16bbb_od3_33 :
    m7ba_16bbb_odBoxOk 3
      ⟨319, 320, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_16bbb_od3_34 :
    m7ba_16bbb_odBoxOk 3
      ⟨320, 321, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_16bbb_od3_35 :
    m7ba_16bbb_odBoxOk 3
      ⟨321, 322, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_16bbb_od3_36 :
    m7ba_16bbb_odBoxOk 3
      ⟨161, 162, 32, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_16bbb_od3_37 :
    m7ba_16bbb_odBoxOk 3
      ⟨162, 163, 32, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_16bbb_od3_38 :
    m7ba_16bbb_odBoxOk 3
      ⟨163, 164, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_16bbb_od3_39 :
    m7ba_16bbb_odBoxOk 3
      ⟨164, 165, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_16bbb_od3_40 :
    m7ba_16bbb_odBoxOk 3
      ⟨165, 166, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_16bbb_od3_41 :
    m7ba_16bbb_odBoxOk 3
      ⟨166, 167, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_16bbb_od3_42 :
    m7ba_16bbb_odBoxOk 3
      ⟨167, 168, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_16bbb_od3_43 :
    m7ba_16bbb_odBoxOk 3
      ⟨168, 169, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_16bbb_od3_44 :
    m7ba_16bbb_odBoxOk 3
      ⟨169, 170, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_16bbb_od3_45 :
    m7ba_16bbb_odBoxOk 3
      ⟨170, 171, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_16bbb_od3_46 :
    m7ba_16bbb_odBoxOk 3
      ⟨171, 173, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_16bbb_od3_47 :
    m7ba_16bbb_odBoxOk 3
      ⟨173, 175, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_16bbb_od3_48 :
    m7ba_16bbb_odBoxOk 3
      ⟨175, 177, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_16bbb_od3_49 :
    m7ba_16bbb_odBoxOk 3
      ⟨177, 179, 32, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_16bbb_od3_50 :
    m7ba_16bbb_odBoxOk 3
      ⟨179, 181, 32, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_16bbb_od3_51 :
    m7ba_16bbb_odBoxOk 3
      ⟨181, 183, 32, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_16bbb_od3_52 :
    m7ba_16bbb_odBoxOk 3
      ⟨183, 185, 32, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_16bbb_od3_53 :
    m7ba_16bbb_odBoxOk 3
      ⟨185, 187, 32, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_16bbb_od3_54 :
    m7ba_16bbb_odBoxOk 3
      ⟨187, 191, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_16bbb_od3_55 :
    m7ba_16bbb_odBoxOk 3
      ⟨191, 195, 32, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_16bbb_od3_56 :
    m7ba_16bbb_odBoxOk 3
      ⟨195, 199, 32, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_16bbb_od3_57 :
    m7ba_16bbb_odBoxOk 3
      ⟨199, 203, 32, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_16bbb_od3_58 :
    m7ba_16bbb_odBoxOk 3
      ⟨203, 207, 32, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_16bbb_od3_59 :
    m7ba_16bbb_odBoxOk 3
      ⟨207, 211, 32, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_16bbb_od3_60 :
    m7ba_16bbb_odBoxOk 3
      ⟨211, 215, 32, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_16bbb_od3_61 :
    m7ba_16bbb_odBoxOk 3
      ⟨215, 219, 32, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_16bbb_od3_62 :
    m7ba_16bbb_odBoxOk 3
      ⟨219, 223, 32, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_16bbb_od3_63 :
    m7ba_16bbb_odBoxOk 3
      ⟨223, 227, 32, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_16bbb_od3_64 :
    m7ba_16bbb_odBoxOk 3
      ⟨227, 235, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_16bbb_od3_65 :
    m7ba_16bbb_odBoxOk 3
      ⟨235, 243, 32, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_16bbb_od3_66 :
    m7ba_16bbb_odBoxOk 3
      ⟨243, 251, 32, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_16bbb_od3_67 :
    m7ba_16bbb_odBoxOk 3
      ⟨251, 259, 32, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_16bbb_od3_68 :
    m7ba_16bbb_odBoxOk 3
      ⟨259, 267, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_16bbb_od3_69 :
    m7ba_16bbb_odBoxOk 3
      ⟨267, 275, 32, 40, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_16bbb_od3_70 :
    m7ba_16bbb_odBoxOk 3
      ⟨275, 283, 32, 40, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_16bbb_od3_71 :
    m7ba_16bbb_odBoxOk 3
      ⟨283, 291, 32, 40, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_16bbb_od3_72 :
    m7ba_16bbb_odBoxOk 3
      ⟨291, 299, 32, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_16bbb_od3_73 :
    m7ba_16bbb_odBoxOk 3
      ⟨299, 307, 32, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_16bbb_od3_74 :
    m7ba_16bbb_odBoxOk 3
      ⟨307, 315, 32, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_16bbb_od3_75 :
    m7ba_16bbb_odBoxOk 3
      ⟨315, 323, 32, 39, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_16bbb_od3_76 :
    m7ba_16bbb_odBoxOk 3
      ⟨323, 331, 32, 38, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_16bbb_od3_77 :
    m7ba_16bbb_odBoxOk 3
      ⟨331, 339, 32, 38, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_16bbb_od3_78 :
    m7ba_16bbb_odBoxOk 3
      ⟨339, 347, 32, 38, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_16bbb_od3_79 :
    m7ba_16bbb_odBoxOk 3
      ⟨347, 355, 32, 38, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_16bbb_od3_80 :
    m7ba_16bbb_odBoxOk 3
      ⟨355, 371, 32, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_16bbb_od3_81 :
    m7ba_16bbb_odBoxOk 3
      ⟨371, 387, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_16bbb_od3_82 :
    m7ba_16bbb_odBoxOk 3
      ⟨387, 403, 32, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_16bbb_od3_83 :
    m7ba_16bbb_odBoxOk 3
      ⟨403, 419, 32, 36, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_16bbb_od3_84 :
    m7ba_16bbb_odBoxOk 3
      ⟨419, 435, 32, 35, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_16bbb_od3_85 :
    m7ba_16bbb_odBoxOk 3
      ⟨435, 451, 32, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_16bbb_od3_86 :
    m7ba_16bbb_odBoxOk 3
      ⟨451, 467, 32, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_16bbb_od3_87 :
    m7ba_16bbb_odBoxOk 3
      ⟨467, 483, 32, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_16bbb_od3_88 :
    m7ba_16bbb_odBoxOk 3
      ⟨483, 499, 32, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_16bbb_od3_89 :
    m7ba_16bbb_odBoxOk 3
      ⟨499, 515, 32, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_16bbb_od3_90 :
    m7ba_16bbb_odBoxOk 3
      ⟨515, 531, 32, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_16bbb_od3_91 :
    m7ba_16bbb_odBoxOk 3
      ⟨531, 547, 32, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_16bbb_od3_92 :
    m7ba_16bbb_odBoxOk 3
      ⟨547, 563, 32, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_16bbb_od3_93 :
    m7ba_16bbb_odBoxOk 3
      ⟨563, 579, 32, 31, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_16bbb_od3_94 :
    m7ba_16bbb_odBoxOk 3
      ⟨579, 595, 32, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_16bbb_od3_95 :
    m7ba_16bbb_odBoxOk 3
      ⟨595, 611, 32, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_16bbb_od3_96 :
    m7ba_16bbb_odBoxOk 3
      ⟨611, 643, 32, 29, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_16bbb_od3_97 :
    m7ba_16bbb_odBoxOk 3
      ⟨643, 675, 32, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_16bbb_od3_98 :
    m7ba_16bbb_odBoxOk 3
      ⟨675, 707, 32, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_16bbb_od3_99 :
    m7ba_16bbb_odBoxOk 3
      ⟨707, 739, 32, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_16bbb_od3_100 :
    m7ba_16bbb_odBoxOk 3
      ⟨739, 771, 32, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_16bbb_od3_101 :
    m7ba_16bbb_odBoxOk 3
      ⟨771, 803, 32, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_16bbb_od3_102 :
    m7ba_16bbb_odBoxOk 3
      ⟨803, 835, 32, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_16bbb_od3_103 :
    m7ba_16bbb_odBoxOk 3
      ⟨835, 867, 32, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_16bbb_od3_104 :
    m7ba_16bbb_odBoxOk 3
      ⟨867, 899, 32, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_16bbb_od3_105 :
    m7ba_16bbb_odBoxOk 3
      ⟨899, 931, 32, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_16bbb_od3_106 :
    m7ba_16bbb_odBoxOk 3
      ⟨931, 963, 32, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_16bbb_od3_107 :
    m7ba_16bbb_odBoxOk 3
      ⟨963, 995, 32, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_16bbb_od3_108 :
    m7ba_16bbb_odBoxOk 3
      ⟨995, 1027, 32, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_16bbb_od3_109 :
    m7ba_16bbb_odBoxOk 3
      ⟨1027, 1091, 32, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_16bbb_od3_110 :
    m7ba_16bbb_odBoxOk 3
      ⟨1091, 1155, 32, 14, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_16bbb_od3_111 :
    m7ba_16bbb_odBoxOk 3
      ⟨1155, 1219, 32, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_16bbb_od3_112 :
    m7ba_16bbb_odBoxOk 3
      ⟨1219, 1283, 32, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_16bbb_od3_113 :
    m7ba_16bbb_odBoxOk 3
      ⟨1283, 1347, 32, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_16bbb_od3_114 :
    m7ba_16bbb_odBoxOk 3
      ⟨1347, 1411, 32, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_16bbb_od3_115 :
    m7ba_16bbb_odBoxOk 3
      ⟨2822, 2947, 64, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_16bbb_od3_116 :
    m7ba_16bbb_odBoxOk 3
      ⟨2947, 3072, 64, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_16bbb_od3_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7ba_16bbb_pPos m7ba_16bbb_pNeg m7ba_16bbb_pPosCol m7ba_16bbb_pNegCol
      2057 2060 5315 5320 4000 3
      48 1
      211 32 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7ba_16bbb_pPos m7ba_16bbb_pNeg m7ba_16bbb_pPosCol m7ba_16bbb_pNegCol
      2057 2060 5315 5320 4000 3
      48 1
      4 1 (m7ba_16bbb_od3_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_16bbb_od3_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_16bbb_od3_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_16bbb_od3_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_16bbb_od3_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_16bbb_od3_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_16bbb_od3_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_16bbb_od3_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_16bbb_od3_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_16bbb_od3_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_16bbb_od3_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_16bbb_od3_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_16bbb_od3_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_16bbb_od3_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_16bbb_od3_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_16bbb_od3_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_16bbb_od3_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_16bbb_od3_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_16bbb_od3_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_16bbb_od3_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_16bbb_od3_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_16bbb_od3_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_16bbb_od3_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_16bbb_od3_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_16bbb_od3_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_16bbb_od3_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_16bbb_od3_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_16bbb_od3_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_16bbb_od3_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_16bbb_od3_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_16bbb_od3_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_16bbb_od3_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_16bbb_od3_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_16bbb_od3_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_16bbb_od3_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_16bbb_od3_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_16bbb_od3_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_16bbb_od3_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_16bbb_od3_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_16bbb_od3_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_16bbb_od3_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_16bbb_od3_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_16bbb_od3_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_16bbb_od3_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_16bbb_od3_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_16bbb_od3_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_16bbb_od3_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_16bbb_od3_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_16bbb_od3_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_16bbb_od3_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_16bbb_od3_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_16bbb_od3_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_16bbb_od3_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_16bbb_od3_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_16bbb_od3_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_16bbb_od3_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_16bbb_od3_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_16bbb_od3_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_16bbb_od3_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_16bbb_od3_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_16bbb_od3_59 <|
  hr
private theorem m7ba_16bbb_od3_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7ba_16bbb_pPos m7ba_16bbb_pNeg m7ba_16bbb_pPosCol m7ba_16bbb_pNegCol
      2057 2060 5315 5320 4000 3
      48 1
      211 32 m7ba_16bbb_od3_boxes_c1 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_16bbb_od3_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_16bbb_od3_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_16bbb_od3_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_16bbb_od3_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_16bbb_od3_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_16bbb_od3_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_16bbb_od3_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_16bbb_od3_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_16bbb_od3_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_16bbb_od3_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_16bbb_od3_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_16bbb_od3_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_16bbb_od3_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_16bbb_od3_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_16bbb_od3_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_16bbb_od3_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_16bbb_od3_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_16bbb_od3_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_16bbb_od3_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_16bbb_od3_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_16bbb_od3_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_16bbb_od3_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_16bbb_od3_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_16bbb_od3_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_16bbb_od3_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_16bbb_od3_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_16bbb_od3_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_16bbb_od3_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_16bbb_od3_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_16bbb_od3_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_16bbb_od3_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_16bbb_od3_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_16bbb_od3_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_16bbb_od3_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_16bbb_od3_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_16bbb_od3_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_16bbb_od3_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_16bbb_od3_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_16bbb_od3_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_16bbb_od3_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_16bbb_od3_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_16bbb_od3_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_16bbb_od3_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_16bbb_od3_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_16bbb_od3_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_16bbb_od3_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_16bbb_od3_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_16bbb_od3_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_16bbb_od3_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_16bbb_od3_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_16bbb_od3_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_16bbb_od3_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_16bbb_od3_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_16bbb_od3_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_16bbb_od3_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_16bbb_od3_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_16bbb_od3_116 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m7ba_16bbb_od3_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7ba_16bbb_pPos m7ba_16bbb_pNeg m7ba_16bbb_pPosCol m7ba_16bbb_pNegCol
      2057 2060 5315 5320 4000 3
      48 1
      4 1 m7ba_16bbb_od3_boxes = true :=
  m7ba_16bbb_od3_ok_s0 <|
  m7ba_16bbb_od3_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
