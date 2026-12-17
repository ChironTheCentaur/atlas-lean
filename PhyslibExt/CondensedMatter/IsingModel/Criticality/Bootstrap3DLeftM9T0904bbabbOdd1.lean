/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T0904bbabbCore

/-!
# Mixed Odd Chunk 1 for `[0.516875,0.517]x[1.400125,1.40025]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [1..1]` for `m9t09_04bbabb` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9t09_04bbabb_od1_0 :
    m9t09_04bbabb_odBoxOk 1
      ⟨16, 17, 8, 46, 10, 0, true⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od1_1 :
    m9t09_04bbabb_odBoxOk 1
      ⟨17, 18, 8, 46, 9, 3, true⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od1_2 :
    m9t09_04bbabb_odBoxOk 1
      ⟨18, 19, 8, 46, 10, 3, true⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od1_3 :
    m9t09_04bbabb_odBoxOk 1
      ⟨19, 20, 8, 46, 11, 3, true⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od1_4 :
    m9t09_04bbabb_odBoxOk 1
      ⟨40, 41, 16, 46, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od1_5 :
    m9t09_04bbabb_odBoxOk 1
      ⟨41, 42, 16, 46, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od1_6 :
    m9t09_04bbabb_odBoxOk 1
      ⟨42, 43, 16, 46, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od1_7 :
    m9t09_04bbabb_odBoxOk 1
      ⟨43, 44, 16, 46, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od1_8 :
    m9t09_04bbabb_odBoxOk 1
      ⟨44, 45, 16, 46, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od1_9 :
    m9t09_04bbabb_odBoxOk 1
      ⟨45, 46, 16, 46, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od1_10 :
    m9t09_04bbabb_odBoxOk 1
      ⟨46, 47, 16, 46, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od1_11 :
    m9t09_04bbabb_odBoxOk 1
      ⟨94, 95, 32, 46, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od1_12 :
    m9t09_04bbabb_odBoxOk 1
      ⟨95, 96, 32, 46, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od1_13 :
    m9t09_04bbabb_odBoxOk 1
      ⟨96, 97, 32, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od1_14 :
    m9t09_04bbabb_odBoxOk 1
      ⟨97, 98, 32, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od1_15 :
    m9t09_04bbabb_odBoxOk 1
      ⟨98, 99, 32, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od1_16 :
    m9t09_04bbabb_odBoxOk 1
      ⟨99, 100, 32, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od1_17 :
    m9t09_04bbabb_odBoxOk 1
      ⟨100, 101, 32, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od1_18 :
    m9t09_04bbabb_odBoxOk 1
      ⟨101, 102, 32, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od1_19 :
    m9t09_04bbabb_odBoxOk 1
      ⟨102, 103, 32, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od1_20 :
    m9t09_04bbabb_odBoxOk 1
      ⟨206, 207, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od1_21 :
    m9t09_04bbabb_odBoxOk 1
      ⟨207, 208, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od1_22 :
    m9t09_04bbabb_odBoxOk 1
      ⟨208, 209, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od1_23 :
    m9t09_04bbabb_odBoxOk 1
      ⟨209, 210, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od1_24 :
    m9t09_04bbabb_odBoxOk 1
      ⟨210, 211, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od1_25 :
    m9t09_04bbabb_odBoxOk 1
      ⟨211, 212, 64, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od1_26 :
    m9t09_04bbabb_odBoxOk 1
      ⟨212, 213, 64, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od1_27 :
    m9t09_04bbabb_odBoxOk 1
      ⟨213, 214, 64, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od1_28 :
    m9t09_04bbabb_odBoxOk 1
      ⟨214, 215, 64, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od1_29 :
    m9t09_04bbabb_odBoxOk 1
      ⟨215, 216, 64, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od1_30 :
    m9t09_04bbabb_odBoxOk 1
      ⟨216, 217, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od1_31 :
    m9t09_04bbabb_odBoxOk 1
      ⟨217, 218, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od1_32 :
    m9t09_04bbabb_odBoxOk 1
      ⟨218, 219, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od1_33 :
    m9t09_04bbabb_odBoxOk 1
      ⟨219, 221, 64, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od1_34 :
    m9t09_04bbabb_odBoxOk 1
      ⟨221, 223, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od1_35 :
    m9t09_04bbabb_odBoxOk 1
      ⟨223, 225, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od1_36 :
    m9t09_04bbabb_odBoxOk 1
      ⟨225, 227, 64, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od1_37 :
    m9t09_04bbabb_odBoxOk 1
      ⟨227, 229, 64, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od1_38 :
    m9t09_04bbabb_odBoxOk 1
      ⟨229, 231, 64, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od1_39 :
    m9t09_04bbabb_odBoxOk 1
      ⟨231, 235, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od1_40 :
    m9t09_04bbabb_odBoxOk 1
      ⟨235, 239, 64, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od1_41 :
    m9t09_04bbabb_odBoxOk 1
      ⟨239, 243, 64, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od1_42 :
    m9t09_04bbabb_odBoxOk 1
      ⟨243, 247, 64, 45, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od1_43 :
    m9t09_04bbabb_odBoxOk 1
      ⟨247, 251, 64, 45, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od1_44 :
    m9t09_04bbabb_odBoxOk 1
      ⟨251, 255, 64, 45, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od1_45 :
    m9t09_04bbabb_odBoxOk 1
      ⟨255, 259, 64, 45, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od1_46 :
    m9t09_04bbabb_odBoxOk 1
      ⟨259, 267, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od1_47 :
    m9t09_04bbabb_odBoxOk 1
      ⟨267, 275, 64, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od1_48 :
    m9t09_04bbabb_odBoxOk 1
      ⟨275, 283, 64, 44, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od1_49 :
    m9t09_04bbabb_odBoxOk 1
      ⟨283, 291, 64, 44, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od1_50 :
    m9t09_04bbabb_odBoxOk 1
      ⟨291, 299, 64, 44, 10, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od1_51 :
    m9t09_04bbabb_odBoxOk 1
      ⟨299, 307, 64, 44, 9, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od1_52 :
    m9t09_04bbabb_odBoxOk 1
      ⟨307, 315, 64, 44, 9, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od1_53 :
    m9t09_04bbabb_odBoxOk 1
      ⟨315, 323, 64, 44, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od1_54 :
    m9t09_04bbabb_odBoxOk 1
      ⟨323, 331, 64, 43, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od1_55 :
    m9t09_04bbabb_odBoxOk 1
      ⟨331, 339, 64, 43, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od1_56 :
    m9t09_04bbabb_odBoxOk 1
      ⟨339, 355, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od1_57 :
    m9t09_04bbabb_odBoxOk 1
      ⟨355, 371, 64, 43, 9, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od1_58 :
    m9t09_04bbabb_odBoxOk 1
      ⟨371, 387, 64, 43, 9, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od1_59 :
    m9t09_04bbabb_odBoxOk 1
      ⟨387, 403, 64, 42, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od1_60 :
    m9t09_04bbabb_odBoxOk 1
      ⟨403, 419, 64, 42, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od1_61 :
    m9t09_04bbabb_odBoxOk 1
      ⟨419, 435, 64, 42, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od1_62 :
    m9t09_04bbabb_odBoxOk 1
      ⟨435, 451, 64, 42, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od1_63 :
    m9t09_04bbabb_odBoxOk 1
      ⟨451, 467, 64, 41, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od1_64 :
    m9t09_04bbabb_odBoxOk 1
      ⟨467, 483, 64, 41, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od1_65 :
    m9t09_04bbabb_odBoxOk 1
      ⟨483, 499, 64, 41, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od1_66 :
    m9t09_04bbabb_odBoxOk 1
      ⟨499, 515, 64, 41, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od1_67 :
    m9t09_04bbabb_odBoxOk 1
      ⟨515, 531, 64, 40, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od1_68 :
    m9t09_04bbabb_odBoxOk 1
      ⟨531, 547, 64, 40, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od1_69 :
    m9t09_04bbabb_odBoxOk 1
      ⟨547, 563, 64, 40, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od1_70 :
    m9t09_04bbabb_odBoxOk 1
      ⟨563, 579, 64, 40, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od1_71 :
    m9t09_04bbabb_odBoxOk 1
      ⟨579, 595, 64, 39, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od1_72 :
    m9t09_04bbabb_odBoxOk 1
      ⟨595, 611, 64, 39, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od1_73 :
    m9t09_04bbabb_odBoxOk 1
      ⟨611, 627, 64, 39, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od1_74 :
    m9t09_04bbabb_odBoxOk 1
      ⟨627, 643, 64, 39, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od1_75 :
    m9t09_04bbabb_odBoxOk 1
      ⟨643, 659, 64, 38, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od1_76 :
    m9t09_04bbabb_odBoxOk 1
      ⟨659, 675, 64, 38, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od1_77 :
    m9t09_04bbabb_odBoxOk 1
      ⟨675, 691, 64, 38, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od1_78 :
    m9t09_04bbabb_odBoxOk 1
      ⟨691, 707, 64, 38, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od1_79 :
    m9t09_04bbabb_odBoxOk 1
      ⟨707, 723, 64, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od1_80 :
    m9t09_04bbabb_odBoxOk 1
      ⟨723, 739, 64, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od1_81 :
    m9t09_04bbabb_odBoxOk 1
      ⟨739, 755, 64, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od1_82 :
    m9t09_04bbabb_odBoxOk 1
      ⟨755, 771, 64, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od1_83 :
    m9t09_04bbabb_odBoxOk 1
      ⟨771, 787, 64, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od1_84 :
    m9t09_04bbabb_odBoxOk 1
      ⟨787, 803, 64, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od1_85 :
    m9t09_04bbabb_odBoxOk 1
      ⟨803, 819, 64, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od1_86 :
    m9t09_04bbabb_odBoxOk 1
      ⟨819, 835, 64, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od1_87 :
    m9t09_04bbabb_odBoxOk 1
      ⟨835, 851, 64, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od1_88 :
    m9t09_04bbabb_odBoxOk 1
      ⟨851, 867, 64, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od1_89 :
    m9t09_04bbabb_odBoxOk 1
      ⟨867, 883, 64, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od1_90 :
    m9t09_04bbabb_odBoxOk 1
      ⟨883, 899, 64, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od1_91 :
    m9t09_04bbabb_odBoxOk 1
      ⟨899, 915, 64, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od1_92 :
    m9t09_04bbabb_odBoxOk 1
      ⟨915, 931, 64, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od1_93 :
    m9t09_04bbabb_odBoxOk 1
      ⟨931, 963, 64, 34, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od1_94 :
    m9t09_04bbabb_odBoxOk 1
      ⟨963, 995, 64, 33, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od1_95 :
    m9t09_04bbabb_odBoxOk 1
      ⟨995, 1027, 64, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od1_96 :
    m9t09_04bbabb_odBoxOk 1
      ⟨1027, 1059, 64, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od1_97 :
    m9t09_04bbabb_odBoxOk 1
      ⟨1059, 1091, 64, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od1_98 :
    m9t09_04bbabb_odBoxOk 1
      ⟨1091, 1123, 64, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od1_99 :
    m9t09_04bbabb_odBoxOk 1
      ⟨1123, 1155, 64, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od1_100 :
    m9t09_04bbabb_odBoxOk 1
      ⟨1155, 1187, 64, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od1_101 :
    m9t09_04bbabb_odBoxOk 1
      ⟨1187, 1219, 64, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od1_102 :
    m9t09_04bbabb_odBoxOk 1
      ⟨1219, 1251, 64, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od1_103 :
    m9t09_04bbabb_odBoxOk 1
      ⟨1251, 1283, 64, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od1_104 :
    m9t09_04bbabb_odBoxOk 1
      ⟨1283, 1315, 64, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od1_105 :
    m9t09_04bbabb_odBoxOk 1
      ⟨1315, 1347, 64, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od1_106 :
    m9t09_04bbabb_odBoxOk 1
      ⟨1347, 1379, 64, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od1_107 :
    m9t09_04bbabb_odBoxOk 1
      ⟨1379, 1443, 64, 27, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od1_108 :
    m9t09_04bbabb_odBoxOk 1
      ⟨1443, 1507, 64, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od1_109 :
    m9t09_04bbabb_odBoxOk 1
      ⟨1507, 1571, 64, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od1_110 :
    m9t09_04bbabb_odBoxOk 1
      ⟨1571, 1635, 64, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od1_111 :
    m9t09_04bbabb_odBoxOk 1
      ⟨1635, 1699, 64, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od1_112 :
    m9t09_04bbabb_odBoxOk 1
      ⟨1699, 1763, 64, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od1_113 :
    m9t09_04bbabb_odBoxOk 1
      ⟨1763, 1827, 64, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od1_114 :
    m9t09_04bbabb_odBoxOk 1
      ⟨1827, 1891, 64, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od1_115 :
    m9t09_04bbabb_odBoxOk 1
      ⟨1891, 1955, 64, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od1_116 :
    m9t09_04bbabb_odBoxOk 1
      ⟨1955, 2019, 64, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od1_117 :
    m9t09_04bbabb_odBoxOk 1
      ⟨2019, 2083, 64, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od1_118 :
    m9t09_04bbabb_odBoxOk 1
      ⟨2083, 2147, 64, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od1_119 :
    m9t09_04bbabb_odBoxOk 1
      ⟨2147, 2211, 64, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od1_120 :
    m9t09_04bbabb_odBoxOk 1
      ⟨2211, 2275, 64, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od1_121 :
    m9t09_04bbabb_odBoxOk 1
      ⟨2275, 2403, 64, 13, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od1_122 :
    m9t09_04bbabb_odBoxOk 1
      ⟨2403, 2531, 64, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od1_123 :
    m9t09_04bbabb_odBoxOk 1
      ⟨2531, 2659, 64, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od1_124 :
    m9t09_04bbabb_odBoxOk 1
      ⟨2659, 2787, 64, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od1_125 :
    m9t09_04bbabb_odBoxOk 1
      ⟨2787, 2915, 64, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od1_126 :
    m9t09_04bbabb_odBoxOk 1
      ⟨2915, 3072, 64, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od1_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t09_04bbabb_pPos m9t09_04bbabb_pNeg m9t09_04bbabb_pPosCol m9t09_04bbabb_pNegCol
      4135 4136 11201 11202 8000 1
      48 1
      403 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t09_04bbabb_pPos m9t09_04bbabb_pNeg m9t09_04bbabb_pPosCol m9t09_04bbabb_pNegCol
      4135 4136 11201 11202 8000 1
      48 1
      2 1 (m9t09_04bbabb_od1_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od1_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od1_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od1_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od1_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od1_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od1_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od1_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od1_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od1_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od1_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od1_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od1_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od1_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od1_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od1_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od1_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od1_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od1_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od1_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od1_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od1_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od1_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od1_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od1_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od1_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od1_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od1_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od1_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od1_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od1_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od1_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od1_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od1_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od1_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od1_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od1_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od1_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od1_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od1_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od1_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od1_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od1_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od1_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od1_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od1_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od1_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od1_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od1_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od1_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od1_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od1_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od1_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od1_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od1_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od1_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od1_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od1_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od1_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od1_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od1_59 <|
  hr
private theorem m9t09_04bbabb_od1_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t09_04bbabb_pPos m9t09_04bbabb_pNeg m9t09_04bbabb_pPosCol m9t09_04bbabb_pNegCol
      4135 4136 11201 11202 8000 1
      48 1
      2211 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t09_04bbabb_pPos m9t09_04bbabb_pNeg m9t09_04bbabb_pPosCol m9t09_04bbabb_pNegCol
      4135 4136 11201 11202 8000 1
      48 1
      403 64 (m9t09_04bbabb_od1_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od1_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od1_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od1_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od1_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od1_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od1_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od1_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od1_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od1_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od1_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od1_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od1_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od1_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od1_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od1_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od1_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od1_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od1_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od1_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od1_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od1_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od1_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od1_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od1_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od1_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od1_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od1_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od1_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od1_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od1_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od1_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od1_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od1_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od1_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od1_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od1_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od1_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od1_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od1_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od1_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od1_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od1_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od1_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od1_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od1_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od1_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od1_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od1_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od1_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od1_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od1_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od1_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od1_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od1_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od1_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od1_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od1_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od1_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od1_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od1_119 <|
  hr
private theorem m9t09_04bbabb_od1_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t09_04bbabb_pPos m9t09_04bbabb_pNeg m9t09_04bbabb_pPosCol m9t09_04bbabb_pNegCol
      4135 4136 11201 11202 8000 1
      48 1
      2211 64 m9t09_04bbabb_od1_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od1_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od1_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od1_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od1_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od1_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od1_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od1_126 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m9t09_04bbabb_od1_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t09_04bbabb_pPos m9t09_04bbabb_pNeg m9t09_04bbabb_pPosCol m9t09_04bbabb_pNegCol
      4135 4136 11201 11202 8000 1
      48 1
      2 1 m9t09_04bbabb_od1_boxes = true :=
  m9t09_04bbabb_od1_ok_s0 <|
  m9t09_04bbabb_od1_ok_s1 <|
  m9t09_04bbabb_od1_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
