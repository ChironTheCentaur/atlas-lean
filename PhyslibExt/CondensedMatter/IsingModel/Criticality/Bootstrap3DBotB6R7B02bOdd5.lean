/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R7B02bCore

/-!
# Mixed Odd Chunk 5 for `[0.518225,0.5184]x[1.39985,1.399915]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [5..5]` for `b6r7b_02b` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b6r7b_02b_od5_0 :
    b6r7b_02b_odBoxOk 5
      ⟨96, 97, 16, 42, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od5_1 :
    b6r7b_02b_odBoxOk 5
      ⟨97, 98, 16, 42, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od5_2 :
    b6r7b_02b_odBoxOk 5
      ⟨98, 99, 16, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od5_3 :
    b6r7b_02b_odBoxOk 5
      ⟨198, 199, 32, 42, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od5_4 :
    b6r7b_02b_odBoxOk 5
      ⟨199, 200, 32, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od5_5 :
    b6r7b_02b_odBoxOk 5
      ⟨200, 201, 32, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od5_6 :
    b6r7b_02b_odBoxOk 5
      ⟨201, 202, 32, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od5_7 :
    b6r7b_02b_odBoxOk 5
      ⟨404, 405, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od5_8 :
    b6r7b_02b_odBoxOk 5
      ⟨405, 406, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od5_9 :
    b6r7b_02b_odBoxOk 5
      ⟨406, 407, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od5_10 :
    b6r7b_02b_odBoxOk 5
      ⟨407, 408, 64, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od5_11 :
    b6r7b_02b_odBoxOk 5
      ⟨408, 409, 64, 42, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od5_12 :
    b6r7b_02b_odBoxOk 5
      ⟨818, 819, 128, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od5_13 :
    b6r7b_02b_odBoxOk 5
      ⟨819, 820, 128, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od5_14 :
    b6r7b_02b_odBoxOk 5
      ⟨820, 821, 128, 42, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od5_15 :
    b6r7b_02b_odBoxOk 5
      ⟨821, 822, 128, 42, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od5_16 :
    b6r7b_02b_odBoxOk 5
      ⟨822, 823, 128, 42, 16, 1, true⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od5_17 :
    b6r7b_02b_odBoxOk 5
      ⟨1646, 1647, 256, 48, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od5_18 :
    b6r7b_02b_odBoxOk 5
      ⟨1647, 1648, 256, 48, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od5_19 :
    b6r7b_02b_odBoxOk 5
      ⟨1648, 1649, 256, 48, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od5_20 :
    b6r7b_02b_odBoxOk 5
      ⟨1649, 1650, 256, 48, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od5_21 :
    b6r7b_02b_odBoxOk 5
      ⟨1650, 1651, 256, 48, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od5_22 :
    b6r7b_02b_odBoxOk 5
      ⟨1651, 1652, 256, 48, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od5_23 :
    b6r7b_02b_odBoxOk 5
      ⟨826, 827, 128, 42, 16, 1, true⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od5_24 :
    b6r7b_02b_odBoxOk 5
      ⟨827, 828, 128, 42, 15, 1, true⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od5_25 :
    b6r7b_02b_odBoxOk 5
      ⟨828, 829, 128, 42, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od5_26 :
    b6r7b_02b_odBoxOk 5
      ⟨829, 830, 128, 42, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od5_27 :
    b6r7b_02b_odBoxOk 5
      ⟨830, 831, 128, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od5_28 :
    b6r7b_02b_odBoxOk 5
      ⟨831, 832, 128, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od5_29 :
    b6r7b_02b_odBoxOk 5
      ⟨832, 833, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od5_30 :
    b6r7b_02b_odBoxOk 5
      ⟨833, 834, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od5_31 :
    b6r7b_02b_odBoxOk 5
      ⟨834, 835, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od5_32 :
    b6r7b_02b_odBoxOk 5
      ⟨835, 836, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od5_33 :
    b6r7b_02b_odBoxOk 5
      ⟨836, 837, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od5_34 :
    b6r7b_02b_odBoxOk 5
      ⟨837, 838, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od5_35 :
    b6r7b_02b_odBoxOk 5
      ⟨419, 420, 64, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od5_36 :
    b6r7b_02b_odBoxOk 5
      ⟨420, 421, 64, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od5_37 :
    b6r7b_02b_odBoxOk 5
      ⟨421, 422, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od5_38 :
    b6r7b_02b_odBoxOk 5
      ⟨422, 423, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od5_39 :
    b6r7b_02b_odBoxOk 5
      ⟨423, 424, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od5_40 :
    b6r7b_02b_odBoxOk 5
      ⟨424, 425, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od5_41 :
    b6r7b_02b_odBoxOk 5
      ⟨425, 426, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od5_42 :
    b6r7b_02b_odBoxOk 5
      ⟨426, 427, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od5_43 :
    b6r7b_02b_odBoxOk 5
      ⟨427, 428, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od5_44 :
    b6r7b_02b_odBoxOk 5
      ⟨428, 429, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od5_45 :
    b6r7b_02b_odBoxOk 5
      ⟨429, 430, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od5_46 :
    b6r7b_02b_odBoxOk 5
      ⟨430, 431, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od5_47 :
    b6r7b_02b_odBoxOk 5
      ⟨431, 432, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od5_48 :
    b6r7b_02b_odBoxOk 5
      ⟨432, 433, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od5_49 :
    b6r7b_02b_odBoxOk 5
      ⟨433, 434, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od5_50 :
    b6r7b_02b_odBoxOk 5
      ⟨434, 435, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od5_51 :
    b6r7b_02b_odBoxOk 5
      ⟨435, 436, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od5_52 :
    b6r7b_02b_odBoxOk 5
      ⟨436, 437, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od5_53 :
    b6r7b_02b_odBoxOk 5
      ⟨437, 438, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od5_54 :
    b6r7b_02b_odBoxOk 5
      ⟨438, 439, 64, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od5_55 :
    b6r7b_02b_odBoxOk 5
      ⟨878, 879, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od5_56 :
    b6r7b_02b_odBoxOk 5
      ⟨879, 880, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od5_57 :
    b6r7b_02b_odBoxOk 5
      ⟨880, 881, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od5_58 :
    b6r7b_02b_odBoxOk 5
      ⟨881, 882, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od5_59 :
    b6r7b_02b_odBoxOk 5
      ⟨882, 883, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od5_60 :
    b6r7b_02b_odBoxOk 5
      ⟨883, 884, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od5_61 :
    b6r7b_02b_odBoxOk 5
      ⟨884, 885, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od5_62 :
    b6r7b_02b_odBoxOk 5
      ⟨885, 886, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od5_63 :
    b6r7b_02b_odBoxOk 5
      ⟨886, 887, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od5_64 :
    b6r7b_02b_odBoxOk 5
      ⟨887, 888, 128, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od5_65 :
    b6r7b_02b_odBoxOk 5
      ⟨888, 889, 128, 42, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od5_66 :
    b6r7b_02b_odBoxOk 5
      ⟨1778, 1779, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od5_67 :
    b6r7b_02b_odBoxOk 5
      ⟨1779, 1780, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od5_68 :
    b6r7b_02b_odBoxOk 5
      ⟨1780, 1781, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od5_69 :
    b6r7b_02b_odBoxOk 5
      ⟨1781, 1782, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od5_70 :
    b6r7b_02b_odBoxOk 5
      ⟨1782, 1783, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od5_71 :
    b6r7b_02b_odBoxOk 5
      ⟨1783, 1784, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od5_72 :
    b6r7b_02b_odBoxOk 5
      ⟨1784, 1785, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od5_73 :
    b6r7b_02b_odBoxOk 5
      ⟨1785, 1787, 256, 42, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od5_74 :
    b6r7b_02b_odBoxOk 5
      ⟨1787, 1789, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od5_75 :
    b6r7b_02b_odBoxOk 5
      ⟨1789, 1791, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od5_76 :
    b6r7b_02b_odBoxOk 5
      ⟨1791, 1793, 256, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od5_77 :
    b6r7b_02b_odBoxOk 5
      ⟨1793, 1795, 256, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od5_78 :
    b6r7b_02b_odBoxOk 5
      ⟨1795, 1797, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od5_79 :
    b6r7b_02b_odBoxOk 5
      ⟨1797, 1799, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od5_80 :
    b6r7b_02b_odBoxOk 5
      ⟨1799, 1803, 256, 41, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od5_81 :
    b6r7b_02b_odBoxOk 5
      ⟨1803, 1807, 256, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od5_82 :
    b6r7b_02b_odBoxOk 5
      ⟨1807, 1811, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od5_83 :
    b6r7b_02b_odBoxOk 5
      ⟨1811, 1815, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od5_84 :
    b6r7b_02b_odBoxOk 5
      ⟨1815, 1819, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od5_85 :
    b6r7b_02b_odBoxOk 5
      ⟨1819, 1823, 256, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od5_86 :
    b6r7b_02b_odBoxOk 5
      ⟨1823, 1827, 256, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od5_87 :
    b6r7b_02b_odBoxOk 5
      ⟨1827, 1835, 256, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od5_88 :
    b6r7b_02b_odBoxOk 5
      ⟨1835, 1843, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od5_89 :
    b6r7b_02b_odBoxOk 5
      ⟨1843, 1851, 256, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od5_90 :
    b6r7b_02b_odBoxOk 5
      ⟨1851, 1859, 256, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od5_91 :
    b6r7b_02b_odBoxOk 5
      ⟨1859, 1867, 256, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od5_92 :
    b6r7b_02b_odBoxOk 5
      ⟨1867, 1875, 256, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od5_93 :
    b6r7b_02b_odBoxOk 5
      ⟨1875, 1883, 256, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od5_94 :
    b6r7b_02b_odBoxOk 5
      ⟨1883, 1891, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od5_95 :
    b6r7b_02b_odBoxOk 5
      ⟨1891, 1907, 256, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od5_96 :
    b6r7b_02b_odBoxOk 5
      ⟨1907, 1923, 256, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od5_97 :
    b6r7b_02b_odBoxOk 5
      ⟨1923, 1939, 256, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od5_98 :
    b6r7b_02b_odBoxOk 5
      ⟨1939, 1955, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od5_99 :
    b6r7b_02b_odBoxOk 5
      ⟨1955, 1971, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od5_100 :
    b6r7b_02b_odBoxOk 5
      ⟨1971, 1987, 256, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od5_101 :
    b6r7b_02b_odBoxOk 5
      ⟨1987, 2003, 256, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od5_102 :
    b6r7b_02b_odBoxOk 5
      ⟨2003, 2019, 256, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od5_103 :
    b6r7b_02b_odBoxOk 5
      ⟨2019, 2051, 256, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od5_104 :
    b6r7b_02b_odBoxOk 5
      ⟨2051, 2083, 256, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od5_105 :
    b6r7b_02b_odBoxOk 5
      ⟨2083, 2115, 256, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od5_106 :
    b6r7b_02b_odBoxOk 5
      ⟨2115, 2147, 256, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od5_107 :
    b6r7b_02b_odBoxOk 5
      ⟨2147, 2179, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od5_108 :
    b6r7b_02b_odBoxOk 5
      ⟨2179, 2211, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od5_109 :
    b6r7b_02b_odBoxOk 5
      ⟨2211, 2243, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od5_110 :
    b6r7b_02b_odBoxOk 5
      ⟨2243, 2275, 256, 40, 10, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od5_111 :
    b6r7b_02b_odBoxOk 5
      ⟨2275, 2307, 256, 40, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od5_112 :
    b6r7b_02b_odBoxOk 5
      ⟨2307, 2339, 256, 39, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od5_113 :
    b6r7b_02b_odBoxOk 5
      ⟨2339, 2403, 256, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od5_114 :
    b6r7b_02b_odBoxOk 5
      ⟨2403, 2467, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od5_115 :
    b6r7b_02b_odBoxOk 5
      ⟨2467, 2531, 256, 39, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od5_116 :
    b6r7b_02b_odBoxOk 5
      ⟨2531, 2595, 256, 39, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od5_117 :
    b6r7b_02b_odBoxOk 5
      ⟨2595, 2659, 256, 38, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od5_118 :
    b6r7b_02b_odBoxOk 5
      ⟨2659, 2723, 256, 38, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od5_119 :
    b6r7b_02b_odBoxOk 5
      ⟨2723, 2787, 256, 38, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od5_120 :
    b6r7b_02b_odBoxOk 5
      ⟨2787, 2851, 256, 38, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od5_121 :
    b6r7b_02b_odBoxOk 5
      ⟨2851, 2915, 256, 37, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od5_122 :
    b6r7b_02b_odBoxOk 5
      ⟨2915, 2979, 256, 37, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od5_123 :
    b6r7b_02b_odBoxOk 5
      ⟨2979, 3043, 256, 37, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od5_124 :
    b6r7b_02b_odBoxOk 5
      ⟨3043, 3107, 256, 37, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od5_125 :
    b6r7b_02b_odBoxOk 5
      ⟨3107, 3171, 256, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od5_126 :
    b6r7b_02b_odBoxOk 5
      ⟨3171, 3299, 256, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od5_127 :
    b6r7b_02b_odBoxOk 5
      ⟨3299, 3427, 256, 36, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od5_128 :
    b6r7b_02b_odBoxOk 5
      ⟨3427, 3555, 256, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od5_129 :
    b6r7b_02b_odBoxOk 5
      ⟨3555, 3683, 256, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od5_130 :
    b6r7b_02b_odBoxOk 5
      ⟨3683, 3811, 256, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od5_131 :
    b6r7b_02b_odBoxOk 5
      ⟨3811, 3939, 256, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od5_132 :
    b6r7b_02b_odBoxOk 5
      ⟨3939, 4067, 256, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od5_133 :
    b6r7b_02b_odBoxOk 5
      ⟨4067, 4195, 256, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od5_134 :
    b6r7b_02b_odBoxOk 5
      ⟨4195, 4323, 256, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od5_135 :
    b6r7b_02b_odBoxOk 5
      ⟨4323, 4451, 256, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od5_136 :
    b6r7b_02b_odBoxOk 5
      ⟨4451, 4579, 256, 31, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od5_137 :
    b6r7b_02b_odBoxOk 5
      ⟨4579, 4707, 256, 31, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od5_138 :
    b6r7b_02b_odBoxOk 5
      ⟨4707, 4835, 256, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od5_139 :
    b6r7b_02b_odBoxOk 5
      ⟨4835, 4963, 256, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od5_140 :
    b6r7b_02b_odBoxOk 5
      ⟨4963, 5091, 256, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od5_141 :
    b6r7b_02b_odBoxOk 5
      ⟨5091, 5347, 256, 29, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od5_142 :
    b6r7b_02b_odBoxOk 5
      ⟨5347, 5603, 256, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od5_143 :
    b6r7b_02b_odBoxOk 5
      ⟨5603, 5859, 256, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od5_144 :
    b6r7b_02b_odBoxOk 5
      ⟨5859, 6115, 256, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od5_145 :
    b6r7b_02b_odBoxOk 5
      ⟨6115, 6371, 256, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od5_146 :
    b6r7b_02b_odBoxOk 5
      ⟨6371, 6627, 256, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od5_147 :
    b6r7b_02b_odBoxOk 5
      ⟨6627, 6883, 256, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od5_148 :
    b6r7b_02b_odBoxOk 5
      ⟨6883, 7139, 256, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od5_149 :
    b6r7b_02b_odBoxOk 5
      ⟨7139, 7395, 256, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od5_150 :
    b6r7b_02b_odBoxOk 5
      ⟨7395, 7651, 256, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od5_151 :
    b6r7b_02b_odBoxOk 5
      ⟨7651, 7907, 256, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od5_152 :
    b6r7b_02b_odBoxOk 5
      ⟨7907, 8163, 256, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od5_153 :
    b6r7b_02b_odBoxOk 5
      ⟨8163, 8675, 256, 17, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od5_154 :
    b6r7b_02b_odBoxOk 5
      ⟨8675, 9187, 256, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od5_155 :
    b6r7b_02b_odBoxOk 5
      ⟨9187, 9699, 256, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od5_156 :
    b6r7b_02b_odBoxOk 5
      ⟨9699, 10211, 256, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od5_157 :
    b6r7b_02b_odBoxOk 5
      ⟨10211, 10723, 256, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od5_158 :
    b6r7b_02b_odBoxOk 5
      ⟨10723, 11235, 256, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od5_159 :
    b6r7b_02b_odBoxOk 5
      ⟨11235, 11747, 256, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od5_160 :
    b6r7b_02b_odBoxOk 5
      ⟨11747, 12288, 256, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od5_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r7b_02b_pPos b6r7b_02b_pNeg b6r7b_02b_pPosCol b6r7b_02b_pNegCol
      103645 103680 279970 279983 200000 5
      48 1
      883 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r7b_02b_pPos b6r7b_02b_pNeg b6r7b_02b_pPosCol b6r7b_02b_pNegCol
      103645 103680 279970 279983 200000 5
      48 1
      6 1 (b6r7b_02b_od5_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od5_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od5_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od5_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od5_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od5_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od5_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od5_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od5_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od5_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od5_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od5_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od5_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od5_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od5_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od5_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od5_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od5_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od5_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od5_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od5_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od5_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od5_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od5_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od5_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od5_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od5_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od5_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od5_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od5_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od5_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od5_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od5_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od5_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od5_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od5_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od5_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od5_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od5_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od5_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od5_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od5_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od5_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od5_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od5_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od5_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od5_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od5_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od5_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od5_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od5_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od5_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od5_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od5_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od5_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od5_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od5_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od5_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od5_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od5_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od5_59 <|
  hr
private theorem b6r7b_02b_od5_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r7b_02b_pPos b6r7b_02b_pNeg b6r7b_02b_pPosCol b6r7b_02b_pNegCol
      103645 103680 279970 279983 200000 5
      48 1
      2787 256 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r7b_02b_pPos b6r7b_02b_pNeg b6r7b_02b_pPosCol b6r7b_02b_pNegCol
      103645 103680 279970 279983 200000 5
      48 1
      883 128 (b6r7b_02b_od5_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od5_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od5_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od5_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od5_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od5_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od5_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od5_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od5_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od5_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od5_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od5_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od5_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od5_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od5_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od5_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od5_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od5_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od5_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od5_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od5_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od5_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od5_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od5_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od5_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od5_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od5_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od5_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od5_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od5_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od5_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od5_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od5_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od5_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od5_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od5_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od5_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od5_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od5_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od5_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od5_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od5_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od5_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od5_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od5_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od5_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od5_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od5_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od5_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od5_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od5_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od5_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od5_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od5_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od5_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od5_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od5_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od5_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od5_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od5_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od5_119 <|
  hr
private theorem b6r7b_02b_od5_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r7b_02b_pPos b6r7b_02b_pNeg b6r7b_02b_pPosCol b6r7b_02b_pNegCol
      103645 103680 279970 279983 200000 5
      48 1
      2787 256 b6r7b_02b_od5_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od5_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od5_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od5_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od5_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od5_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od5_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od5_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od5_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od5_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od5_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od5_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od5_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od5_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od5_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od5_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od5_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od5_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od5_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od5_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od5_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od5_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od5_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od5_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od5_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od5_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od5_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od5_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od5_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od5_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od5_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od5_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od5_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od5_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od5_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od5_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od5_155 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od5_156 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od5_157 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od5_158 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od5_159 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od5_160 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem b6r7b_02b_od5_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r7b_02b_pPos b6r7b_02b_pNeg b6r7b_02b_pPosCol b6r7b_02b_pNegCol
      103645 103680 279970 279983 200000 5
      48 1
      6 1 b6r7b_02b_od5_boxes = true :=
  b6r7b_02b_od5_ok_s0 <|
  b6r7b_02b_od5_ok_s1 <|
  b6r7b_02b_od5_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
