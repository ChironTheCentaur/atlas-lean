/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7Ba14bbbCore

/-!
# Mixed Odd Chunk 5 for `[0.51425,0.515]x[1.31875,1.32]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [5..5]` for `m7ba_14bbb` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m7ba_14bbb_od5_0 :
    m7ba_14bbb_odBoxOk 5
      ⟨96, 97, 16, 42, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_14bbb_od5_1 :
    m7ba_14bbb_odBoxOk 5
      ⟨97, 98, 16, 42, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_14bbb_od5_2 :
    m7ba_14bbb_odBoxOk 5
      ⟨98, 99, 16, 42, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_14bbb_od5_3 :
    m7ba_14bbb_odBoxOk 5
      ⟨99, 100, 16, 42, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_14bbb_od5_4 :
    m7ba_14bbb_odBoxOk 5
      ⟨100, 101, 16, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_14bbb_od5_5 :
    m7ba_14bbb_odBoxOk 5
      ⟨202, 203, 32, 42, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_14bbb_od5_6 :
    m7ba_14bbb_odBoxOk 5
      ⟨203, 204, 32, 42, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_14bbb_od5_7 :
    m7ba_14bbb_odBoxOk 5
      ⟨204, 205, 32, 42, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_14bbb_od5_8 :
    m7ba_14bbb_odBoxOk 5
      ⟨205, 206, 32, 42, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_14bbb_od5_9 :
    m7ba_14bbb_odBoxOk 5
      ⟨206, 207, 32, 42, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_14bbb_od5_10 :
    m7ba_14bbb_odBoxOk 5
      ⟨207, 208, 32, 42, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_14bbb_od5_11 :
    m7ba_14bbb_odBoxOk 5
      ⟨208, 209, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_14bbb_od5_12 :
    m7ba_14bbb_odBoxOk 5
      ⟨209, 210, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_14bbb_od5_13 :
    m7ba_14bbb_odBoxOk 5
      ⟨210, 211, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_14bbb_od5_14 :
    m7ba_14bbb_odBoxOk 5
      ⟨211, 212, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_14bbb_od5_15 :
    m7ba_14bbb_odBoxOk 5
      ⟨212, 213, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_14bbb_od5_16 :
    m7ba_14bbb_odBoxOk 5
      ⟨213, 214, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_14bbb_od5_17 :
    m7ba_14bbb_odBoxOk 5
      ⟨214, 215, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_14bbb_od5_18 :
    m7ba_14bbb_odBoxOk 5
      ⟨215, 216, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_14bbb_od5_19 :
    m7ba_14bbb_odBoxOk 5
      ⟨216, 217, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_14bbb_od5_20 :
    m7ba_14bbb_odBoxOk 5
      ⟨217, 218, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_14bbb_od5_21 :
    m7ba_14bbb_odBoxOk 5
      ⟨218, 219, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_14bbb_od5_22 :
    m7ba_14bbb_odBoxOk 5
      ⟨219, 220, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_14bbb_od5_23 :
    m7ba_14bbb_odBoxOk 5
      ⟨220, 221, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_14bbb_od5_24 :
    m7ba_14bbb_odBoxOk 5
      ⟨221, 222, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_14bbb_od5_25 :
    m7ba_14bbb_odBoxOk 5
      ⟨222, 223, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_14bbb_od5_26 :
    m7ba_14bbb_odBoxOk 5
      ⟨223, 224, 32, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_14bbb_od5_27 :
    m7ba_14bbb_odBoxOk 5
      ⟨224, 225, 32, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_14bbb_od5_28 :
    m7ba_14bbb_odBoxOk 5
      ⟨225, 226, 32, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_14bbb_od5_29 :
    m7ba_14bbb_odBoxOk 5
      ⟨226, 227, 32, 41, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_14bbb_od5_30 :
    m7ba_14bbb_odBoxOk 5
      ⟨454, 455, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_14bbb_od5_31 :
    m7ba_14bbb_odBoxOk 5
      ⟨455, 456, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_14bbb_od5_32 :
    m7ba_14bbb_odBoxOk 5
      ⟨456, 457, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_14bbb_od5_33 :
    m7ba_14bbb_odBoxOk 5
      ⟨457, 458, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_14bbb_od5_34 :
    m7ba_14bbb_odBoxOk 5
      ⟨458, 459, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_14bbb_od5_35 :
    m7ba_14bbb_odBoxOk 5
      ⟨459, 461, 64, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_14bbb_od5_36 :
    m7ba_14bbb_odBoxOk 5
      ⟨461, 463, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_14bbb_od5_37 :
    m7ba_14bbb_odBoxOk 5
      ⟨463, 465, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_14bbb_od5_38 :
    m7ba_14bbb_odBoxOk 5
      ⟨465, 467, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_14bbb_od5_39 :
    m7ba_14bbb_odBoxOk 5
      ⟨467, 469, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_14bbb_od5_40 :
    m7ba_14bbb_odBoxOk 5
      ⟨469, 471, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_14bbb_od5_41 :
    m7ba_14bbb_odBoxOk 5
      ⟨471, 473, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_14bbb_od5_42 :
    m7ba_14bbb_odBoxOk 5
      ⟨473, 475, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_14bbb_od5_43 :
    m7ba_14bbb_odBoxOk 5
      ⟨475, 477, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_14bbb_od5_44 :
    m7ba_14bbb_odBoxOk 5
      ⟨477, 479, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_14bbb_od5_45 :
    m7ba_14bbb_odBoxOk 5
      ⟨479, 483, 64, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_14bbb_od5_46 :
    m7ba_14bbb_odBoxOk 5
      ⟨483, 487, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_14bbb_od5_47 :
    m7ba_14bbb_odBoxOk 5
      ⟨487, 491, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_14bbb_od5_48 :
    m7ba_14bbb_odBoxOk 5
      ⟨491, 495, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_14bbb_od5_49 :
    m7ba_14bbb_odBoxOk 5
      ⟨495, 499, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_14bbb_od5_50 :
    m7ba_14bbb_odBoxOk 5
      ⟨499, 503, 64, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_14bbb_od5_51 :
    m7ba_14bbb_odBoxOk 5
      ⟨503, 507, 64, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_14bbb_od5_52 :
    m7ba_14bbb_odBoxOk 5
      ⟨507, 511, 64, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_14bbb_od5_53 :
    m7ba_14bbb_odBoxOk 5
      ⟨511, 515, 64, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_14bbb_od5_54 :
    m7ba_14bbb_odBoxOk 5
      ⟨515, 523, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_14bbb_od5_55 :
    m7ba_14bbb_odBoxOk 5
      ⟨523, 531, 64, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_14bbb_od5_56 :
    m7ba_14bbb_odBoxOk 5
      ⟨531, 539, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_14bbb_od5_57 :
    m7ba_14bbb_odBoxOk 5
      ⟨539, 547, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_14bbb_od5_58 :
    m7ba_14bbb_odBoxOk 5
      ⟨547, 555, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_14bbb_od5_59 :
    m7ba_14bbb_odBoxOk 5
      ⟨555, 563, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_14bbb_od5_60 :
    m7ba_14bbb_odBoxOk 5
      ⟨563, 571, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_14bbb_od5_61 :
    m7ba_14bbb_odBoxOk 5
      ⟨571, 579, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_14bbb_od5_62 :
    m7ba_14bbb_odBoxOk 5
      ⟨579, 587, 64, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_14bbb_od5_63 :
    m7ba_14bbb_odBoxOk 5
      ⟨587, 595, 64, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_14bbb_od5_64 :
    m7ba_14bbb_odBoxOk 5
      ⟨595, 603, 64, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_14bbb_od5_65 :
    m7ba_14bbb_odBoxOk 5
      ⟨603, 619, 64, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_14bbb_od5_66 :
    m7ba_14bbb_odBoxOk 5
      ⟨619, 635, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_14bbb_od5_67 :
    m7ba_14bbb_odBoxOk 5
      ⟨635, 651, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_14bbb_od5_68 :
    m7ba_14bbb_odBoxOk 5
      ⟨651, 667, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_14bbb_od5_69 :
    m7ba_14bbb_odBoxOk 5
      ⟨667, 683, 64, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_14bbb_od5_70 :
    m7ba_14bbb_odBoxOk 5
      ⟨683, 699, 64, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_14bbb_od5_71 :
    m7ba_14bbb_odBoxOk 5
      ⟨699, 715, 64, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_14bbb_od5_72 :
    m7ba_14bbb_odBoxOk 5
      ⟨715, 731, 64, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_14bbb_od5_73 :
    m7ba_14bbb_odBoxOk 5
      ⟨731, 747, 64, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_14bbb_od5_74 :
    m7ba_14bbb_odBoxOk 5
      ⟨747, 763, 64, 37, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_14bbb_od5_75 :
    m7ba_14bbb_odBoxOk 5
      ⟨763, 779, 64, 37, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_14bbb_od5_76 :
    m7ba_14bbb_odBoxOk 5
      ⟨779, 795, 64, 36, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_14bbb_od5_77 :
    m7ba_14bbb_odBoxOk 5
      ⟨795, 811, 64, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_14bbb_od5_78 :
    m7ba_14bbb_odBoxOk 5
      ⟨811, 827, 64, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_14bbb_od5_79 :
    m7ba_14bbb_odBoxOk 5
      ⟨827, 859, 64, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_14bbb_od5_80 :
    m7ba_14bbb_odBoxOk 5
      ⟨859, 891, 64, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_14bbb_od5_81 :
    m7ba_14bbb_odBoxOk 5
      ⟨891, 923, 64, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_14bbb_od5_82 :
    m7ba_14bbb_odBoxOk 5
      ⟨923, 955, 64, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_14bbb_od5_83 :
    m7ba_14bbb_odBoxOk 5
      ⟨955, 987, 64, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_14bbb_od5_84 :
    m7ba_14bbb_odBoxOk 5
      ⟨987, 1019, 64, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_14bbb_od5_85 :
    m7ba_14bbb_odBoxOk 5
      ⟨1019, 1051, 64, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_14bbb_od5_86 :
    m7ba_14bbb_odBoxOk 5
      ⟨1051, 1083, 64, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_14bbb_od5_87 :
    m7ba_14bbb_odBoxOk 5
      ⟨1083, 1115, 64, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_14bbb_od5_88 :
    m7ba_14bbb_odBoxOk 5
      ⟨1115, 1147, 64, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_14bbb_od5_89 :
    m7ba_14bbb_odBoxOk 5
      ⟨1147, 1179, 64, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_14bbb_od5_90 :
    m7ba_14bbb_odBoxOk 5
      ⟨1179, 1211, 64, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_14bbb_od5_91 :
    m7ba_14bbb_odBoxOk 5
      ⟨1211, 1243, 64, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_14bbb_od5_92 :
    m7ba_14bbb_odBoxOk 5
      ⟨1243, 1275, 64, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_14bbb_od5_93 :
    m7ba_14bbb_odBoxOk 5
      ⟨1275, 1339, 64, 29, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_14bbb_od5_94 :
    m7ba_14bbb_odBoxOk 5
      ⟨1339, 1403, 64, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_14bbb_od5_95 :
    m7ba_14bbb_odBoxOk 5
      ⟨1403, 1467, 64, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_14bbb_od5_96 :
    m7ba_14bbb_odBoxOk 5
      ⟨1467, 1531, 64, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_14bbb_od5_97 :
    m7ba_14bbb_odBoxOk 5
      ⟨1531, 1595, 64, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_14bbb_od5_98 :
    m7ba_14bbb_odBoxOk 5
      ⟨1595, 1659, 64, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_14bbb_od5_99 :
    m7ba_14bbb_odBoxOk 5
      ⟨1659, 1723, 64, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_14bbb_od5_100 :
    m7ba_14bbb_odBoxOk 5
      ⟨1723, 1787, 64, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_14bbb_od5_101 :
    m7ba_14bbb_odBoxOk 5
      ⟨1787, 1851, 64, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_14bbb_od5_102 :
    m7ba_14bbb_odBoxOk 5
      ⟨1851, 1915, 64, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_14bbb_od5_103 :
    m7ba_14bbb_odBoxOk 5
      ⟨1915, 1979, 64, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_14bbb_od5_104 :
    m7ba_14bbb_odBoxOk 5
      ⟨1979, 2043, 64, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_14bbb_od5_105 :
    m7ba_14bbb_odBoxOk 5
      ⟨2043, 2171, 64, 17, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_14bbb_od5_106 :
    m7ba_14bbb_odBoxOk 5
      ⟨2171, 2299, 64, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_14bbb_od5_107 :
    m7ba_14bbb_odBoxOk 5
      ⟨2299, 2427, 64, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_14bbb_od5_108 :
    m7ba_14bbb_odBoxOk 5
      ⟨2427, 2555, 64, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_14bbb_od5_109 :
    m7ba_14bbb_odBoxOk 5
      ⟨2555, 2683, 64, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_14bbb_od5_110 :
    m7ba_14bbb_odBoxOk 5
      ⟨2683, 2811, 64, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_14bbb_od5_111 :
    m7ba_14bbb_odBoxOk 5
      ⟨2811, 2939, 64, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_14bbb_od5_112 :
    m7ba_14bbb_odBoxOk 5
      ⟨2939, 3072, 64, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_14bbb_od5_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7ba_14bbb_pPos m7ba_14bbb_pNeg m7ba_14bbb_pPosCol m7ba_14bbb_pNegCol
      2057 2060 5275 5280 4000 5
      48 1
      563 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7ba_14bbb_pPos m7ba_14bbb_pNeg m7ba_14bbb_pPosCol m7ba_14bbb_pNegCol
      2057 2060 5275 5280 4000 5
      48 1
      6 1 (m7ba_14bbb_od5_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_14bbb_od5_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_14bbb_od5_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_14bbb_od5_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_14bbb_od5_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_14bbb_od5_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_14bbb_od5_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_14bbb_od5_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_14bbb_od5_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_14bbb_od5_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_14bbb_od5_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_14bbb_od5_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_14bbb_od5_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_14bbb_od5_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_14bbb_od5_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_14bbb_od5_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_14bbb_od5_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_14bbb_od5_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_14bbb_od5_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_14bbb_od5_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_14bbb_od5_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_14bbb_od5_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_14bbb_od5_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_14bbb_od5_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_14bbb_od5_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_14bbb_od5_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_14bbb_od5_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_14bbb_od5_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_14bbb_od5_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_14bbb_od5_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_14bbb_od5_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_14bbb_od5_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_14bbb_od5_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_14bbb_od5_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_14bbb_od5_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_14bbb_od5_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_14bbb_od5_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_14bbb_od5_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_14bbb_od5_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_14bbb_od5_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_14bbb_od5_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_14bbb_od5_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_14bbb_od5_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_14bbb_od5_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_14bbb_od5_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_14bbb_od5_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_14bbb_od5_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_14bbb_od5_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_14bbb_od5_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_14bbb_od5_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_14bbb_od5_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_14bbb_od5_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_14bbb_od5_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_14bbb_od5_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_14bbb_od5_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_14bbb_od5_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_14bbb_od5_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_14bbb_od5_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_14bbb_od5_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_14bbb_od5_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_14bbb_od5_59 <|
  hr
private theorem m7ba_14bbb_od5_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7ba_14bbb_pPos m7ba_14bbb_pNeg m7ba_14bbb_pPosCol m7ba_14bbb_pNegCol
      2057 2060 5275 5280 4000 5
      48 1
      563 64 m7ba_14bbb_od5_boxes_c1 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_14bbb_od5_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_14bbb_od5_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_14bbb_od5_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_14bbb_od5_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_14bbb_od5_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_14bbb_od5_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_14bbb_od5_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_14bbb_od5_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_14bbb_od5_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_14bbb_od5_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_14bbb_od5_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_14bbb_od5_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_14bbb_od5_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_14bbb_od5_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_14bbb_od5_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_14bbb_od5_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_14bbb_od5_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_14bbb_od5_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_14bbb_od5_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_14bbb_od5_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_14bbb_od5_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_14bbb_od5_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_14bbb_od5_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_14bbb_od5_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_14bbb_od5_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_14bbb_od5_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_14bbb_od5_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_14bbb_od5_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_14bbb_od5_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_14bbb_od5_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_14bbb_od5_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_14bbb_od5_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_14bbb_od5_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_14bbb_od5_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_14bbb_od5_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_14bbb_od5_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_14bbb_od5_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_14bbb_od5_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_14bbb_od5_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_14bbb_od5_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_14bbb_od5_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_14bbb_od5_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_14bbb_od5_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_14bbb_od5_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_14bbb_od5_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_14bbb_od5_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_14bbb_od5_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_14bbb_od5_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_14bbb_od5_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_14bbb_od5_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_14bbb_od5_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_14bbb_od5_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_14bbb_od5_112 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m7ba_14bbb_od5_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7ba_14bbb_pPos m7ba_14bbb_pNeg m7ba_14bbb_pPosCol m7ba_14bbb_pNegCol
      2057 2060 5275 5280 4000 5
      48 1
      6 1 m7ba_14bbb_od5_boxes = true :=
  m7ba_14bbb_od5_ok_s0 <|
  m7ba_14bbb_od5_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
