/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7A20abaaCore

/-!
# Mixed Odd Chunk 2 for `[0.51425,0.514625]x[1.21,1.21125]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [2..2]` for `m7a_20abaa` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m7a_20abaa_od2_0 :
    m7a_20abaa_odBoxOk 2
      ⟨48, 49, 16, 45, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_20abaa_od2_1 :
    m7a_20abaa_odBoxOk 2
      ⟨49, 50, 16, 45, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_20abaa_od2_2 :
    m7a_20abaa_odBoxOk 2
      ⟨50, 51, 16, 45, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_20abaa_od2_3 :
    m7a_20abaa_odBoxOk 2
      ⟨51, 52, 16, 45, 12, 4, true⟩ = true := by
  decide +kernel
private theorem m7a_20abaa_od2_4 :
    m7a_20abaa_odBoxOk 2
      ⟨104, 105, 32, 45, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_20abaa_od2_5 :
    m7a_20abaa_odBoxOk 2
      ⟨105, 106, 32, 45, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_20abaa_od2_6 :
    m7a_20abaa_odBoxOk 2
      ⟨106, 107, 32, 45, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_20abaa_od2_7 :
    m7a_20abaa_odBoxOk 2
      ⟨107, 108, 32, 45, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_20abaa_od2_8 :
    m7a_20abaa_odBoxOk 2
      ⟨216, 217, 64, 45, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_20abaa_od2_9 :
    m7a_20abaa_odBoxOk 2
      ⟨217, 218, 64, 45, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_20abaa_od2_10 :
    m7a_20abaa_odBoxOk 2
      ⟨218, 219, 64, 45, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_20abaa_od2_11 :
    m7a_20abaa_odBoxOk 2
      ⟨219, 220, 64, 45, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_20abaa_od2_12 :
    m7a_20abaa_odBoxOk 2
      ⟨220, 221, 64, 45, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_20abaa_od2_13 :
    m7a_20abaa_odBoxOk 2
      ⟨221, 222, 64, 45, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_20abaa_od2_14 :
    m7a_20abaa_odBoxOk 2
      ⟨222, 223, 64, 45, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_20abaa_od2_15 :
    m7a_20abaa_odBoxOk 2
      ⟨223, 224, 64, 45, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_20abaa_od2_16 :
    m7a_20abaa_odBoxOk 2
      ⟨448, 449, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_20abaa_od2_17 :
    m7a_20abaa_odBoxOk 2
      ⟨449, 450, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_20abaa_od2_18 :
    m7a_20abaa_odBoxOk 2
      ⟨225, 226, 64, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_20abaa_od2_19 :
    m7a_20abaa_odBoxOk 2
      ⟨226, 227, 64, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_20abaa_od2_20 :
    m7a_20abaa_odBoxOk 2
      ⟨227, 228, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_20abaa_od2_21 :
    m7a_20abaa_odBoxOk 2
      ⟨228, 229, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_20abaa_od2_22 :
    m7a_20abaa_odBoxOk 2
      ⟨229, 230, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_20abaa_od2_23 :
    m7a_20abaa_odBoxOk 2
      ⟨230, 231, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_20abaa_od2_24 :
    m7a_20abaa_odBoxOk 2
      ⟨231, 232, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_20abaa_od2_25 :
    m7a_20abaa_odBoxOk 2
      ⟨232, 233, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_20abaa_od2_26 :
    m7a_20abaa_odBoxOk 2
      ⟨233, 235, 64, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_20abaa_od2_27 :
    m7a_20abaa_odBoxOk 2
      ⟨235, 237, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_20abaa_od2_28 :
    m7a_20abaa_odBoxOk 2
      ⟨237, 239, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_20abaa_od2_29 :
    m7a_20abaa_odBoxOk 2
      ⟨239, 241, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_20abaa_od2_30 :
    m7a_20abaa_odBoxOk 2
      ⟨241, 243, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_20abaa_od2_31 :
    m7a_20abaa_odBoxOk 2
      ⟨243, 245, 64, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_20abaa_od2_32 :
    m7a_20abaa_odBoxOk 2
      ⟨245, 247, 64, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_20abaa_od2_33 :
    m7a_20abaa_odBoxOk 2
      ⟨247, 249, 64, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_20abaa_od2_34 :
    m7a_20abaa_odBoxOk 2
      ⟨249, 251, 64, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_20abaa_od2_35 :
    m7a_20abaa_odBoxOk 2
      ⟨251, 253, 64, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_20abaa_od2_36 :
    m7a_20abaa_odBoxOk 2
      ⟨253, 255, 64, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_20abaa_od2_37 :
    m7a_20abaa_odBoxOk 2
      ⟨255, 257, 64, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_20abaa_od2_38 :
    m7a_20abaa_odBoxOk 2
      ⟨257, 259, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_20abaa_od2_39 :
    m7a_20abaa_odBoxOk 2
      ⟨259, 261, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_20abaa_od2_40 :
    m7a_20abaa_odBoxOk 2
      ⟨261, 263, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_20abaa_od2_41 :
    m7a_20abaa_odBoxOk 2
      ⟨263, 265, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_20abaa_od2_42 :
    m7a_20abaa_odBoxOk 2
      ⟨265, 267, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_20abaa_od2_43 :
    m7a_20abaa_odBoxOk 2
      ⟨267, 269, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_20abaa_od2_44 :
    m7a_20abaa_odBoxOk 2
      ⟨269, 271, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_20abaa_od2_45 :
    m7a_20abaa_odBoxOk 2
      ⟨271, 273, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_20abaa_od2_46 :
    m7a_20abaa_odBoxOk 2
      ⟨273, 275, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_20abaa_od2_47 :
    m7a_20abaa_odBoxOk 2
      ⟨275, 277, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_20abaa_od2_48 :
    m7a_20abaa_odBoxOk 2
      ⟨277, 279, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_20abaa_od2_49 :
    m7a_20abaa_odBoxOk 2
      ⟨279, 281, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_20abaa_od2_50 :
    m7a_20abaa_odBoxOk 2
      ⟨281, 283, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_20abaa_od2_51 :
    m7a_20abaa_odBoxOk 2
      ⟨283, 285, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_20abaa_od2_52 :
    m7a_20abaa_odBoxOk 2
      ⟨285, 287, 64, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_20abaa_od2_53 :
    m7a_20abaa_odBoxOk 2
      ⟨287, 291, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_20abaa_od2_54 :
    m7a_20abaa_odBoxOk 2
      ⟨291, 295, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_20abaa_od2_55 :
    m7a_20abaa_odBoxOk 2
      ⟨295, 299, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_20abaa_od2_56 :
    m7a_20abaa_odBoxOk 2
      ⟨299, 303, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_20abaa_od2_57 :
    m7a_20abaa_odBoxOk 2
      ⟨303, 307, 64, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_20abaa_od2_58 :
    m7a_20abaa_odBoxOk 2
      ⟨307, 311, 64, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_20abaa_od2_59 :
    m7a_20abaa_odBoxOk 2
      ⟨311, 315, 64, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_20abaa_od2_60 :
    m7a_20abaa_odBoxOk 2
      ⟨315, 319, 64, 44, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_20abaa_od2_61 :
    m7a_20abaa_odBoxOk 2
      ⟨319, 323, 64, 44, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_20abaa_od2_62 :
    m7a_20abaa_odBoxOk 2
      ⟨323, 327, 64, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_20abaa_od2_63 :
    m7a_20abaa_odBoxOk 2
      ⟨327, 331, 64, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_20abaa_od2_64 :
    m7a_20abaa_odBoxOk 2
      ⟨331, 339, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_20abaa_od2_65 :
    m7a_20abaa_odBoxOk 2
      ⟨339, 347, 64, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_20abaa_od2_66 :
    m7a_20abaa_odBoxOk 2
      ⟨347, 355, 64, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_20abaa_od2_67 :
    m7a_20abaa_odBoxOk 2
      ⟨355, 363, 64, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_20abaa_od2_68 :
    m7a_20abaa_odBoxOk 2
      ⟨363, 371, 64, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_20abaa_od2_69 :
    m7a_20abaa_odBoxOk 2
      ⟨371, 379, 64, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_20abaa_od2_70 :
    m7a_20abaa_odBoxOk 2
      ⟨379, 387, 64, 43, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_20abaa_od2_71 :
    m7a_20abaa_odBoxOk 2
      ⟨387, 395, 64, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_20abaa_od2_72 :
    m7a_20abaa_odBoxOk 2
      ⟨395, 403, 64, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_20abaa_od2_73 :
    m7a_20abaa_odBoxOk 2
      ⟨403, 419, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_20abaa_od2_74 :
    m7a_20abaa_odBoxOk 2
      ⟨419, 435, 64, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_20abaa_od2_75 :
    m7a_20abaa_odBoxOk 2
      ⟨435, 451, 64, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_20abaa_od2_76 :
    m7a_20abaa_odBoxOk 2
      ⟨451, 467, 64, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_20abaa_od2_77 :
    m7a_20abaa_odBoxOk 2
      ⟨467, 483, 64, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_20abaa_od2_78 :
    m7a_20abaa_odBoxOk 2
      ⟨483, 499, 64, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_20abaa_od2_79 :
    m7a_20abaa_odBoxOk 2
      ⟨499, 515, 64, 41, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_20abaa_od2_80 :
    m7a_20abaa_odBoxOk 2
      ⟨515, 531, 64, 40, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_20abaa_od2_81 :
    m7a_20abaa_odBoxOk 2
      ⟨531, 547, 64, 40, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_20abaa_od2_82 :
    m7a_20abaa_odBoxOk 2
      ⟨547, 563, 64, 40, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_20abaa_od2_83 :
    m7a_20abaa_odBoxOk 2
      ⟨563, 579, 64, 40, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_20abaa_od2_84 :
    m7a_20abaa_odBoxOk 2
      ⟨579, 595, 64, 39, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_20abaa_od2_85 :
    m7a_20abaa_odBoxOk 2
      ⟨595, 611, 64, 39, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_20abaa_od2_86 :
    m7a_20abaa_odBoxOk 2
      ⟨611, 643, 64, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_20abaa_od2_87 :
    m7a_20abaa_odBoxOk 2
      ⟨643, 675, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_20abaa_od2_88 :
    m7a_20abaa_odBoxOk 2
      ⟨675, 707, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_20abaa_od2_89 :
    m7a_20abaa_odBoxOk 2
      ⟨707, 739, 64, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_20abaa_od2_90 :
    m7a_20abaa_odBoxOk 2
      ⟨739, 771, 64, 37, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_20abaa_od2_91 :
    m7a_20abaa_odBoxOk 2
      ⟨771, 803, 64, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_20abaa_od2_92 :
    m7a_20abaa_odBoxOk 2
      ⟨803, 835, 64, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_20abaa_od2_93 :
    m7a_20abaa_odBoxOk 2
      ⟨835, 867, 64, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_20abaa_od2_94 :
    m7a_20abaa_odBoxOk 2
      ⟨867, 899, 64, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_20abaa_od2_95 :
    m7a_20abaa_odBoxOk 2
      ⟨899, 931, 64, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_20abaa_od2_96 :
    m7a_20abaa_odBoxOk 2
      ⟨931, 963, 64, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_20abaa_od2_97 :
    m7a_20abaa_odBoxOk 2
      ⟨963, 995, 64, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_20abaa_od2_98 :
    m7a_20abaa_odBoxOk 2
      ⟨995, 1027, 64, 33, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_20abaa_od2_99 :
    m7a_20abaa_odBoxOk 2
      ⟨1027, 1091, 64, 32, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_20abaa_od2_100 :
    m7a_20abaa_odBoxOk 2
      ⟨1091, 1155, 64, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_20abaa_od2_101 :
    m7a_20abaa_odBoxOk 2
      ⟨1155, 1219, 64, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_20abaa_od2_102 :
    m7a_20abaa_odBoxOk 2
      ⟨1219, 1283, 64, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_20abaa_od2_103 :
    m7a_20abaa_odBoxOk 2
      ⟨1283, 1347, 64, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_20abaa_od2_104 :
    m7a_20abaa_odBoxOk 2
      ⟨1347, 1411, 64, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_20abaa_od2_105 :
    m7a_20abaa_odBoxOk 2
      ⟨1411, 1475, 64, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_20abaa_od2_106 :
    m7a_20abaa_odBoxOk 2
      ⟨1475, 1539, 64, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_20abaa_od2_107 :
    m7a_20abaa_odBoxOk 2
      ⟨1539, 1603, 64, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_20abaa_od2_108 :
    m7a_20abaa_odBoxOk 2
      ⟨1603, 1667, 64, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_20abaa_od2_109 :
    m7a_20abaa_odBoxOk 2
      ⟨1667, 1731, 64, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_20abaa_od2_110 :
    m7a_20abaa_odBoxOk 2
      ⟨1731, 1859, 64, 21, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_20abaa_od2_111 :
    m7a_20abaa_odBoxOk 2
      ⟨1859, 1987, 64, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_20abaa_od2_112 :
    m7a_20abaa_odBoxOk 2
      ⟨1987, 2115, 64, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_20abaa_od2_113 :
    m7a_20abaa_odBoxOk 2
      ⟨2115, 2243, 64, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_20abaa_od2_114 :
    m7a_20abaa_odBoxOk 2
      ⟨2243, 2371, 64, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_20abaa_od2_115 :
    m7a_20abaa_odBoxOk 2
      ⟨2371, 2499, 64, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_20abaa_od2_116 :
    m7a_20abaa_odBoxOk 2
      ⟨2499, 2627, 64, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_20abaa_od2_117 :
    m7a_20abaa_odBoxOk 2
      ⟨2627, 2755, 64, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_20abaa_od2_118 :
    m7a_20abaa_odBoxOk 2
      ⟨2755, 2883, 64, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_20abaa_od2_119 :
    m7a_20abaa_odBoxOk 2
      ⟨2883, 3072, 64, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_20abaa_od2_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7a_20abaa_pPos m7a_20abaa_pNeg m7a_20abaa_pPosCol m7a_20abaa_pNegCol
      4114 4117 9680 9690 8000 2
      48 1
      315 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7a_20abaa_pPos m7a_20abaa_pNeg m7a_20abaa_pPosCol m7a_20abaa_pNegCol
      4114 4117 9680 9690 8000 2
      48 1
      3 1 (m7a_20abaa_od2_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_20abaa_od2_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_20abaa_od2_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_20abaa_od2_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_20abaa_od2_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_20abaa_od2_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_20abaa_od2_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_20abaa_od2_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_20abaa_od2_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_20abaa_od2_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_20abaa_od2_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_20abaa_od2_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_20abaa_od2_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_20abaa_od2_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_20abaa_od2_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_20abaa_od2_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_20abaa_od2_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_20abaa_od2_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_20abaa_od2_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_20abaa_od2_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_20abaa_od2_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_20abaa_od2_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_20abaa_od2_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_20abaa_od2_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_20abaa_od2_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_20abaa_od2_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_20abaa_od2_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_20abaa_od2_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_20abaa_od2_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_20abaa_od2_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_20abaa_od2_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_20abaa_od2_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_20abaa_od2_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_20abaa_od2_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_20abaa_od2_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_20abaa_od2_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_20abaa_od2_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_20abaa_od2_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_20abaa_od2_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_20abaa_od2_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_20abaa_od2_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_20abaa_od2_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_20abaa_od2_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_20abaa_od2_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_20abaa_od2_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_20abaa_od2_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_20abaa_od2_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_20abaa_od2_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_20abaa_od2_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_20abaa_od2_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_20abaa_od2_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_20abaa_od2_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_20abaa_od2_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_20abaa_od2_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_20abaa_od2_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_20abaa_od2_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_20abaa_od2_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_20abaa_od2_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_20abaa_od2_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_20abaa_od2_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_20abaa_od2_59 <|
  hr
private theorem m7a_20abaa_od2_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7a_20abaa_pPos m7a_20abaa_pNeg m7a_20abaa_pPosCol m7a_20abaa_pNegCol
      4114 4117 9680 9690 8000 2
      48 1
      315 64 m7a_20abaa_od2_boxes_c1 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_20abaa_od2_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_20abaa_od2_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_20abaa_od2_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_20abaa_od2_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_20abaa_od2_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_20abaa_od2_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_20abaa_od2_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_20abaa_od2_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_20abaa_od2_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_20abaa_od2_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_20abaa_od2_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_20abaa_od2_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_20abaa_od2_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_20abaa_od2_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_20abaa_od2_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_20abaa_od2_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_20abaa_od2_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_20abaa_od2_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_20abaa_od2_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_20abaa_od2_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_20abaa_od2_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_20abaa_od2_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_20abaa_od2_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_20abaa_od2_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_20abaa_od2_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_20abaa_od2_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_20abaa_od2_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_20abaa_od2_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_20abaa_od2_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_20abaa_od2_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_20abaa_od2_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_20abaa_od2_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_20abaa_od2_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_20abaa_od2_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_20abaa_od2_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_20abaa_od2_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_20abaa_od2_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_20abaa_od2_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_20abaa_od2_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_20abaa_od2_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_20abaa_od2_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_20abaa_od2_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_20abaa_od2_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_20abaa_od2_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_20abaa_od2_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_20abaa_od2_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_20abaa_od2_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_20abaa_od2_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_20abaa_od2_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_20abaa_od2_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_20abaa_od2_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_20abaa_od2_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_20abaa_od2_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_20abaa_od2_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_20abaa_od2_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_20abaa_od2_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_20abaa_od2_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_20abaa_od2_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_20abaa_od2_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_20abaa_od2_119 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m7a_20abaa_od2_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7a_20abaa_pPos m7a_20abaa_pNeg m7a_20abaa_pPosCol m7a_20abaa_pNegCol
      4114 4117 9680 9690 8000 2
      48 1
      3 1 m7a_20abaa_od2_boxes = true :=
  m7a_20abaa_od2_ok_s0 <|
  m7a_20abaa_od2_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
