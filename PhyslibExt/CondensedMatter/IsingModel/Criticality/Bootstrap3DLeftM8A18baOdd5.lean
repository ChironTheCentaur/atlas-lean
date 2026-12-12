/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM8A18baCore

/-!
# Mixed Odd Chunk 5 for `[0.516,0.517]x[1.2125,1.21375]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [5..5]` for `m8a_18ba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m8a_18ba_od5_0 :
    m8a_18ba_odBoxOk 5
      ⟨48, 49, 8, 42, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_18ba_od5_1 :
    m8a_18ba_odBoxOk 5
      ⟨98, 99, 16, 42, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_18ba_od5_2 :
    m8a_18ba_odBoxOk 5
      ⟨99, 100, 16, 42, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_18ba_od5_3 :
    m8a_18ba_odBoxOk 5
      ⟨200, 201, 32, 42, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_18ba_od5_4 :
    m8a_18ba_odBoxOk 5
      ⟨201, 202, 32, 42, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_18ba_od5_5 :
    m8a_18ba_odBoxOk 5
      ⟨202, 203, 32, 42, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_18ba_od5_6 :
    m8a_18ba_odBoxOk 5
      ⟨203, 204, 32, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_18ba_od5_7 :
    m8a_18ba_odBoxOk 5
      ⟨204, 205, 32, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_18ba_od5_8 :
    m8a_18ba_odBoxOk 5
      ⟨410, 411, 64, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_18ba_od5_9 :
    m8a_18ba_odBoxOk 5
      ⟨411, 412, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_18ba_od5_10 :
    m8a_18ba_odBoxOk 5
      ⟨412, 413, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_18ba_od5_11 :
    m8a_18ba_odBoxOk 5
      ⟨413, 414, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_18ba_od5_12 :
    m8a_18ba_odBoxOk 5
      ⟨414, 415, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_18ba_od5_13 :
    m8a_18ba_odBoxOk 5
      ⟨415, 416, 64, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_18ba_od5_14 :
    m8a_18ba_odBoxOk 5
      ⟨416, 417, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_18ba_od5_15 :
    m8a_18ba_odBoxOk 5
      ⟨417, 418, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_18ba_od5_16 :
    m8a_18ba_odBoxOk 5
      ⟨209, 210, 32, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_18ba_od5_17 :
    m8a_18ba_odBoxOk 5
      ⟨210, 211, 32, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_18ba_od5_18 :
    m8a_18ba_odBoxOk 5
      ⟨211, 212, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_18ba_od5_19 :
    m8a_18ba_odBoxOk 5
      ⟨212, 213, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_18ba_od5_20 :
    m8a_18ba_odBoxOk 5
      ⟨213, 214, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_18ba_od5_21 :
    m8a_18ba_odBoxOk 5
      ⟨214, 215, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_18ba_od5_22 :
    m8a_18ba_odBoxOk 5
      ⟨215, 216, 32, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_18ba_od5_23 :
    m8a_18ba_odBoxOk 5
      ⟨216, 217, 32, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_18ba_od5_24 :
    m8a_18ba_odBoxOk 5
      ⟨217, 219, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_18ba_od5_25 :
    m8a_18ba_odBoxOk 5
      ⟨219, 221, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_18ba_od5_26 :
    m8a_18ba_odBoxOk 5
      ⟨221, 223, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_18ba_od5_27 :
    m8a_18ba_odBoxOk 5
      ⟨223, 225, 32, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_18ba_od5_28 :
    m8a_18ba_odBoxOk 5
      ⟨225, 227, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_18ba_od5_29 :
    m8a_18ba_odBoxOk 5
      ⟨227, 229, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_18ba_od5_30 :
    m8a_18ba_odBoxOk 5
      ⟨229, 231, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_18ba_od5_31 :
    m8a_18ba_odBoxOk 5
      ⟨231, 233, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_18ba_od5_32 :
    m8a_18ba_odBoxOk 5
      ⟨233, 235, 32, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_18ba_od5_33 :
    m8a_18ba_odBoxOk 5
      ⟨235, 237, 32, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_18ba_od5_34 :
    m8a_18ba_odBoxOk 5
      ⟨237, 239, 32, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_18ba_od5_35 :
    m8a_18ba_odBoxOk 5
      ⟨239, 241, 32, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_18ba_od5_36 :
    m8a_18ba_odBoxOk 5
      ⟨241, 243, 32, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_18ba_od5_37 :
    m8a_18ba_odBoxOk 5
      ⟨243, 245, 32, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_18ba_od5_38 :
    m8a_18ba_odBoxOk 5
      ⟨245, 247, 32, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_18ba_od5_39 :
    m8a_18ba_odBoxOk 5
      ⟨247, 249, 32, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_18ba_od5_40 :
    m8a_18ba_odBoxOk 5
      ⟨249, 251, 32, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_18ba_od5_41 :
    m8a_18ba_odBoxOk 5
      ⟨251, 253, 32, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_18ba_od5_42 :
    m8a_18ba_odBoxOk 5
      ⟨253, 255, 32, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_18ba_od5_43 :
    m8a_18ba_odBoxOk 5
      ⟨255, 257, 32, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_18ba_od5_44 :
    m8a_18ba_odBoxOk 5
      ⟨257, 259, 32, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_18ba_od5_45 :
    m8a_18ba_odBoxOk 5
      ⟨259, 261, 32, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_18ba_od5_46 :
    m8a_18ba_odBoxOk 5
      ⟨261, 263, 32, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_18ba_od5_47 :
    m8a_18ba_odBoxOk 5
      ⟨263, 265, 32, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_18ba_od5_48 :
    m8a_18ba_odBoxOk 5
      ⟨265, 267, 32, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_18ba_od5_49 :
    m8a_18ba_odBoxOk 5
      ⟨267, 269, 32, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_18ba_od5_50 :
    m8a_18ba_odBoxOk 5
      ⟨269, 271, 32, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_18ba_od5_51 :
    m8a_18ba_odBoxOk 5
      ⟨271, 273, 32, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_18ba_od5_52 :
    m8a_18ba_odBoxOk 5
      ⟨273, 275, 32, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_18ba_od5_53 :
    m8a_18ba_odBoxOk 5
      ⟨275, 277, 32, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_18ba_od5_54 :
    m8a_18ba_odBoxOk 5
      ⟨277, 279, 32, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_18ba_od5_55 :
    m8a_18ba_odBoxOk 5
      ⟨279, 281, 32, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_18ba_od5_56 :
    m8a_18ba_odBoxOk 5
      ⟨281, 283, 32, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_18ba_od5_57 :
    m8a_18ba_odBoxOk 5
      ⟨283, 285, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_18ba_od5_58 :
    m8a_18ba_odBoxOk 5
      ⟨285, 287, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_18ba_od5_59 :
    m8a_18ba_odBoxOk 5
      ⟨287, 289, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_18ba_od5_60 :
    m8a_18ba_odBoxOk 5
      ⟨289, 291, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_18ba_od5_61 :
    m8a_18ba_odBoxOk 5
      ⟨291, 293, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_18ba_od5_62 :
    m8a_18ba_odBoxOk 5
      ⟨293, 295, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_18ba_od5_63 :
    m8a_18ba_odBoxOk 5
      ⟨295, 297, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_18ba_od5_64 :
    m8a_18ba_odBoxOk 5
      ⟨297, 299, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_18ba_od5_65 :
    m8a_18ba_odBoxOk 5
      ⟨299, 303, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_18ba_od5_66 :
    m8a_18ba_odBoxOk 5
      ⟨303, 307, 32, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_18ba_od5_67 :
    m8a_18ba_odBoxOk 5
      ⟨307, 311, 32, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_18ba_od5_68 :
    m8a_18ba_odBoxOk 5
      ⟨311, 315, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_18ba_od5_69 :
    m8a_18ba_odBoxOk 5
      ⟨315, 319, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_18ba_od5_70 :
    m8a_18ba_odBoxOk 5
      ⟨319, 323, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_18ba_od5_71 :
    m8a_18ba_odBoxOk 5
      ⟨323, 327, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_18ba_od5_72 :
    m8a_18ba_odBoxOk 5
      ⟨327, 331, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_18ba_od5_73 :
    m8a_18ba_odBoxOk 5
      ⟨331, 335, 32, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_18ba_od5_74 :
    m8a_18ba_odBoxOk 5
      ⟨335, 339, 32, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_18ba_od5_75 :
    m8a_18ba_odBoxOk 5
      ⟨339, 343, 32, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_18ba_od5_76 :
    m8a_18ba_odBoxOk 5
      ⟨343, 347, 32, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_18ba_od5_77 :
    m8a_18ba_odBoxOk 5
      ⟨347, 351, 32, 38, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_18ba_od5_78 :
    m8a_18ba_odBoxOk 5
      ⟨351, 355, 32, 38, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_18ba_od5_79 :
    m8a_18ba_odBoxOk 5
      ⟨355, 363, 32, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_18ba_od5_80 :
    m8a_18ba_odBoxOk 5
      ⟨363, 371, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_18ba_od5_81 :
    m8a_18ba_odBoxOk 5
      ⟨371, 379, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_18ba_od5_82 :
    m8a_18ba_odBoxOk 5
      ⟨379, 387, 32, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_18ba_od5_83 :
    m8a_18ba_odBoxOk 5
      ⟨387, 395, 32, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_18ba_od5_84 :
    m8a_18ba_odBoxOk 5
      ⟨395, 403, 32, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_18ba_od5_85 :
    m8a_18ba_odBoxOk 5
      ⟨403, 411, 32, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_18ba_od5_86 :
    m8a_18ba_odBoxOk 5
      ⟨411, 419, 32, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_18ba_od5_87 :
    m8a_18ba_odBoxOk 5
      ⟨419, 427, 32, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_18ba_od5_88 :
    m8a_18ba_odBoxOk 5
      ⟨427, 435, 32, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_18ba_od5_89 :
    m8a_18ba_odBoxOk 5
      ⟨435, 443, 32, 35, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_18ba_od5_90 :
    m8a_18ba_odBoxOk 5
      ⟨443, 451, 32, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_18ba_od5_91 :
    m8a_18ba_odBoxOk 5
      ⟨451, 459, 32, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_18ba_od5_92 :
    m8a_18ba_odBoxOk 5
      ⟨459, 475, 32, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_18ba_od5_93 :
    m8a_18ba_odBoxOk 5
      ⟨475, 491, 32, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_18ba_od5_94 :
    m8a_18ba_odBoxOk 5
      ⟨491, 507, 32, 33, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_18ba_od5_95 :
    m8a_18ba_odBoxOk 5
      ⟨507, 523, 32, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_18ba_od5_96 :
    m8a_18ba_odBoxOk 5
      ⟨523, 539, 32, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_18ba_od5_97 :
    m8a_18ba_odBoxOk 5
      ⟨539, 555, 32, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_18ba_od5_98 :
    m8a_18ba_odBoxOk 5
      ⟨555, 571, 32, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_18ba_od5_99 :
    m8a_18ba_odBoxOk 5
      ⟨571, 587, 32, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_18ba_od5_100 :
    m8a_18ba_odBoxOk 5
      ⟨587, 603, 32, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_18ba_od5_101 :
    m8a_18ba_odBoxOk 5
      ⟨603, 619, 32, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_18ba_od5_102 :
    m8a_18ba_odBoxOk 5
      ⟨619, 635, 32, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_18ba_od5_103 :
    m8a_18ba_odBoxOk 5
      ⟨635, 651, 32, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_18ba_od5_104 :
    m8a_18ba_odBoxOk 5
      ⟨651, 667, 32, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_18ba_od5_105 :
    m8a_18ba_odBoxOk 5
      ⟨667, 699, 32, 28, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_18ba_od5_106 :
    m8a_18ba_odBoxOk 5
      ⟨699, 731, 32, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_18ba_od5_107 :
    m8a_18ba_odBoxOk 5
      ⟨731, 763, 32, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_18ba_od5_108 :
    m8a_18ba_odBoxOk 5
      ⟨763, 795, 32, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_18ba_od5_109 :
    m8a_18ba_odBoxOk 5
      ⟨795, 827, 32, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_18ba_od5_110 :
    m8a_18ba_odBoxOk 5
      ⟨827, 859, 32, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_18ba_od5_111 :
    m8a_18ba_odBoxOk 5
      ⟨859, 891, 32, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_18ba_od5_112 :
    m8a_18ba_odBoxOk 5
      ⟨891, 923, 32, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_18ba_od5_113 :
    m8a_18ba_odBoxOk 5
      ⟨923, 955, 32, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_18ba_od5_114 :
    m8a_18ba_odBoxOk 5
      ⟨955, 987, 32, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_18ba_od5_115 :
    m8a_18ba_odBoxOk 5
      ⟨987, 1019, 32, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_18ba_od5_116 :
    m8a_18ba_odBoxOk 5
      ⟨1019, 1051, 32, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_18ba_od5_117 :
    m8a_18ba_odBoxOk 5
      ⟨1051, 1083, 32, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_18ba_od5_118 :
    m8a_18ba_odBoxOk 5
      ⟨1083, 1115, 32, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_18ba_od5_119 :
    m8a_18ba_odBoxOk 5
      ⟨1115, 1179, 32, 14, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_18ba_od5_120 :
    m8a_18ba_odBoxOk 5
      ⟨1179, 1243, 32, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_18ba_od5_121 :
    m8a_18ba_odBoxOk 5
      ⟨1243, 1307, 32, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_18ba_od5_122 :
    m8a_18ba_odBoxOk 5
      ⟨1307, 1371, 32, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_18ba_od5_123 :
    m8a_18ba_odBoxOk 5
      ⟨1371, 1435, 32, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_18ba_od5_124 :
    m8a_18ba_odBoxOk 5
      ⟨2870, 2971, 64, 4, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_18ba_od5_125 :
    m8a_18ba_odBoxOk 5
      ⟨2971, 3072, 64, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_18ba_od5_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8a_18ba_pPos m8a_18ba_pNeg m8a_18ba_pPosCol m8a_18ba_pNegCol
      2064 2068 4850 4855 4000 5
      48 1
      289 32 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8a_18ba_pPos m8a_18ba_pNeg m8a_18ba_pPosCol m8a_18ba_pNegCol
      2064 2068 4850 4855 4000 5
      48 1
      6 1 (m8a_18ba_od5_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_18ba_od5_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_18ba_od5_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_18ba_od5_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_18ba_od5_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_18ba_od5_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_18ba_od5_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_18ba_od5_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_18ba_od5_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_18ba_od5_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_18ba_od5_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_18ba_od5_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_18ba_od5_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_18ba_od5_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_18ba_od5_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_18ba_od5_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_18ba_od5_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_18ba_od5_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_18ba_od5_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_18ba_od5_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_18ba_od5_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_18ba_od5_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_18ba_od5_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_18ba_od5_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_18ba_od5_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_18ba_od5_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_18ba_od5_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_18ba_od5_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_18ba_od5_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_18ba_od5_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_18ba_od5_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_18ba_od5_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_18ba_od5_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_18ba_od5_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_18ba_od5_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_18ba_od5_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_18ba_od5_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_18ba_od5_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_18ba_od5_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_18ba_od5_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_18ba_od5_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_18ba_od5_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_18ba_od5_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_18ba_od5_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_18ba_od5_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_18ba_od5_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_18ba_od5_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_18ba_od5_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_18ba_od5_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_18ba_od5_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_18ba_od5_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_18ba_od5_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_18ba_od5_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_18ba_od5_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_18ba_od5_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_18ba_od5_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_18ba_od5_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_18ba_od5_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_18ba_od5_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_18ba_od5_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_18ba_od5_59 <|
  hr
private theorem m8a_18ba_od5_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8a_18ba_pPos m8a_18ba_pNeg m8a_18ba_pPosCol m8a_18ba_pNegCol
      2064 2068 4850 4855 4000 5
      48 1
      1179 32 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8a_18ba_pPos m8a_18ba_pNeg m8a_18ba_pPosCol m8a_18ba_pNegCol
      2064 2068 4850 4855 4000 5
      48 1
      289 32 (m8a_18ba_od5_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_18ba_od5_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_18ba_od5_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_18ba_od5_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_18ba_od5_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_18ba_od5_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_18ba_od5_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_18ba_od5_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_18ba_od5_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_18ba_od5_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_18ba_od5_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_18ba_od5_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_18ba_od5_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_18ba_od5_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_18ba_od5_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_18ba_od5_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_18ba_od5_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_18ba_od5_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_18ba_od5_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_18ba_od5_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_18ba_od5_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_18ba_od5_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_18ba_od5_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_18ba_od5_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_18ba_od5_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_18ba_od5_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_18ba_od5_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_18ba_od5_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_18ba_od5_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_18ba_od5_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_18ba_od5_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_18ba_od5_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_18ba_od5_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_18ba_od5_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_18ba_od5_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_18ba_od5_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_18ba_od5_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_18ba_od5_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_18ba_od5_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_18ba_od5_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_18ba_od5_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_18ba_od5_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_18ba_od5_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_18ba_od5_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_18ba_od5_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_18ba_od5_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_18ba_od5_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_18ba_od5_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_18ba_od5_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_18ba_od5_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_18ba_od5_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_18ba_od5_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_18ba_od5_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_18ba_od5_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_18ba_od5_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_18ba_od5_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_18ba_od5_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_18ba_od5_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_18ba_od5_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_18ba_od5_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_18ba_od5_119 <|
  hr
private theorem m8a_18ba_od5_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8a_18ba_pPos m8a_18ba_pNeg m8a_18ba_pPosCol m8a_18ba_pNegCol
      2064 2068 4850 4855 4000 5
      48 1
      1179 32 m8a_18ba_od5_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_18ba_od5_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_18ba_od5_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_18ba_od5_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_18ba_od5_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_18ba_od5_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_18ba_od5_125 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m8a_18ba_od5_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8a_18ba_pPos m8a_18ba_pNeg m8a_18ba_pPosCol m8a_18ba_pNegCol
      2064 2068 4850 4855 4000 5
      48 1
      6 1 m8a_18ba_od5_boxes = true :=
  m8a_18ba_od5_ok_s0 <|
  m8a_18ba_od5_ok_s1 <|
  m8a_18ba_od5_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
