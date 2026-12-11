/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6Q103bbaCore

/-!
# Mixed Odd Chunk 4 for `[0.518225,0.5184]x[1.396,1.39625]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [4..4]` for `b6q1_03bba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b6q1_03bba_od4_0 :
    b6q1_03bba_odBoxOk 4
      ⟨320, 321, 64, 43, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od4_1 :
    b6q1_03bba_odBoxOk 4
      ⟨321, 323, 64, 43, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od4_2 :
    b6q1_03bba_odBoxOk 4
      ⟨323, 327, 64, 43, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od4_3 :
    b6q1_03bba_odBoxOk 4
      ⟨327, 331, 64, 43, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od4_4 :
    b6q1_03bba_odBoxOk 4
      ⟨331, 339, 64, 43, 12, 4, true⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od4_5 :
    b6q1_03bba_odBoxOk 4
      ⟨339, 347, 64, 43, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od4_6 :
    b6q1_03bba_odBoxOk 4
      ⟨347, 351, 64, 43, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od4_7 :
    b6q1_03bba_odBoxOk 4
      ⟨351, 355, 64, 43, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od4_8 :
    b6q1_03bba_odBoxOk 4
      ⟨355, 359, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od4_9 :
    b6q1_03bba_odBoxOk 4
      ⟨359, 363, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od4_10 :
    b6q1_03bba_odBoxOk 4
      ⟨363, 367, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od4_11 :
    b6q1_03bba_odBoxOk 4
      ⟨367, 371, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od4_12 :
    b6q1_03bba_odBoxOk 4
      ⟨371, 375, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od4_13 :
    b6q1_03bba_odBoxOk 4
      ⟨375, 377, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od4_14 :
    b6q1_03bba_odBoxOk 4
      ⟨377, 379, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od4_15 :
    b6q1_03bba_odBoxOk 4
      ⟨379, 381, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od4_16 :
    b6q1_03bba_odBoxOk 4
      ⟨381, 383, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od4_17 :
    b6q1_03bba_odBoxOk 4
      ⟨383, 385, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od4_18 :
    b6q1_03bba_odBoxOk 4
      ⟨385, 387, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od4_19 :
    b6q1_03bba_odBoxOk 4
      ⟨387, 388, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od4_20 :
    b6q1_03bba_odBoxOk 4
      ⟨388, 389, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od4_21 :
    b6q1_03bba_odBoxOk 4
      ⟨389, 390, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od4_22 :
    b6q1_03bba_odBoxOk 4
      ⟨780, 781, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od4_23 :
    b6q1_03bba_odBoxOk 4
      ⟨781, 782, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od4_24 :
    b6q1_03bba_odBoxOk 4
      ⟨782, 783, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od4_25 :
    b6q1_03bba_odBoxOk 4
      ⟨783, 784, 128, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od4_26 :
    b6q1_03bba_odBoxOk 4
      ⟨784, 785, 128, 42, 17, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od4_27 :
    b6q1_03bba_odBoxOk 4
      ⟨1570, 1571, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od4_28 :
    b6q1_03bba_odBoxOk 4
      ⟨1571, 1573, 256, 42, 17, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od4_29 :
    b6q1_03bba_odBoxOk 4
      ⟨1573, 1575, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od4_30 :
    b6q1_03bba_odBoxOk 4
      ⟨1575, 1577, 256, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od4_31 :
    b6q1_03bba_odBoxOk 4
      ⟨1577, 1579, 256, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od4_32 :
    b6q1_03bba_odBoxOk 4
      ⟨1579, 1583, 256, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od4_33 :
    b6q1_03bba_odBoxOk 4
      ⟨1583, 1587, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od4_34 :
    b6q1_03bba_odBoxOk 4
      ⟨1587, 1591, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od4_35 :
    b6q1_03bba_odBoxOk 4
      ⟨1591, 1595, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od4_36 :
    b6q1_03bba_odBoxOk 4
      ⟨1595, 1603, 256, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od4_37 :
    b6q1_03bba_odBoxOk 4
      ⟨1603, 1611, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od4_38 :
    b6q1_03bba_odBoxOk 4
      ⟨1611, 1619, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od4_39 :
    b6q1_03bba_odBoxOk 4
      ⟨1619, 1627, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od4_40 :
    b6q1_03bba_odBoxOk 4
      ⟨1627, 1635, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od4_41 :
    b6q1_03bba_odBoxOk 4
      ⟨1635, 1651, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od4_42 :
    b6q1_03bba_odBoxOk 4
      ⟨1651, 1667, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od4_43 :
    b6q1_03bba_odBoxOk 4
      ⟨1667, 1683, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od4_44 :
    b6q1_03bba_odBoxOk 4
      ⟨1683, 1699, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od4_45 :
    b6q1_03bba_odBoxOk 4
      ⟨1699, 1715, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od4_46 :
    b6q1_03bba_odBoxOk 4
      ⟨1715, 1731, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od4_47 :
    b6q1_03bba_odBoxOk 4
      ⟨1731, 1747, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od4_48 :
    b6q1_03bba_odBoxOk 4
      ⟨1747, 1763, 256, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od4_49 :
    b6q1_03bba_odBoxOk 4
      ⟨1763, 1795, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od4_50 :
    b6q1_03bba_odBoxOk 4
      ⟨1795, 1827, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od4_51 :
    b6q1_03bba_odBoxOk 4
      ⟨1827, 1859, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od4_52 :
    b6q1_03bba_odBoxOk 4
      ⟨1859, 1891, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od4_53 :
    b6q1_03bba_odBoxOk 4
      ⟨1891, 1923, 256, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od4_54 :
    b6q1_03bba_odBoxOk 4
      ⟨1923, 1955, 256, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od4_55 :
    b6q1_03bba_odBoxOk 4
      ⟨1955, 1987, 256, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od4_56 :
    b6q1_03bba_odBoxOk 4
      ⟨1987, 2019, 256, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od4_57 :
    b6q1_03bba_odBoxOk 4
      ⟨2019, 2051, 256, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od4_58 :
    b6q1_03bba_odBoxOk 4
      ⟨2051, 2083, 256, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od4_59 :
    b6q1_03bba_odBoxOk 4
      ⟨2083, 2115, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od4_60 :
    b6q1_03bba_odBoxOk 4
      ⟨2115, 2147, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od4_61 :
    b6q1_03bba_odBoxOk 4
      ⟨2147, 2179, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od4_62 :
    b6q1_03bba_odBoxOk 4
      ⟨2179, 2211, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od4_63 :
    b6q1_03bba_odBoxOk 4
      ⟨2211, 2243, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od4_64 :
    b6q1_03bba_odBoxOk 4
      ⟨2243, 2275, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od4_65 :
    b6q1_03bba_odBoxOk 4
      ⟨2275, 2307, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od4_66 :
    b6q1_03bba_odBoxOk 4
      ⟨2307, 2339, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od4_67 :
    b6q1_03bba_odBoxOk 4
      ⟨2339, 2371, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od4_68 :
    b6q1_03bba_odBoxOk 4
      ⟨2371, 2403, 256, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od4_69 :
    b6q1_03bba_odBoxOk 4
      ⟨2403, 2435, 256, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od4_70 :
    b6q1_03bba_odBoxOk 4
      ⟨2435, 2467, 256, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od4_71 :
    b6q1_03bba_odBoxOk 4
      ⟨2467, 2499, 256, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od4_72 :
    b6q1_03bba_odBoxOk 4
      ⟨2499, 2531, 256, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od4_73 :
    b6q1_03bba_odBoxOk 4
      ⟨2531, 2563, 256, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od4_74 :
    b6q1_03bba_odBoxOk 4
      ⟨2563, 2579, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od4_75 :
    b6q1_03bba_odBoxOk 4
      ⟨2579, 2595, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od4_76 :
    b6q1_03bba_odBoxOk 4
      ⟨2595, 2611, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od4_77 :
    b6q1_03bba_odBoxOk 4
      ⟨2611, 2627, 256, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od4_78 :
    b6q1_03bba_odBoxOk 4
      ⟨2627, 2643, 256, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od4_79 :
    b6q1_03bba_odBoxOk 4
      ⟨2643, 2659, 256, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od4_80 :
    b6q1_03bba_odBoxOk 4
      ⟨2659, 2675, 256, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od4_81 :
    b6q1_03bba_odBoxOk 4
      ⟨2675, 2691, 256, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od4_82 :
    b6q1_03bba_odBoxOk 4
      ⟨2691, 2707, 256, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od4_83 :
    b6q1_03bba_odBoxOk 4
      ⟨2707, 2723, 256, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od4_84 :
    b6q1_03bba_odBoxOk 4
      ⟨2723, 2739, 256, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od4_85 :
    b6q1_03bba_odBoxOk 4
      ⟨2739, 2747, 256, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od4_86 :
    b6q1_03bba_odBoxOk 4
      ⟨2747, 2755, 256, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od4_87 :
    b6q1_03bba_odBoxOk 4
      ⟨2755, 2763, 256, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od4_88 :
    b6q1_03bba_odBoxOk 4
      ⟨2763, 2771, 256, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od4_89 :
    b6q1_03bba_odBoxOk 4
      ⟨2771, 2779, 256, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od4_90 :
    b6q1_03bba_odBoxOk 4
      ⟨2779, 2787, 256, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od4_91 :
    b6q1_03bba_odBoxOk 4
      ⟨2787, 2795, 256, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od4_92 :
    b6q1_03bba_odBoxOk 4
      ⟨2795, 2803, 256, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od4_93 :
    b6q1_03bba_odBoxOk 4
      ⟨2803, 2811, 256, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od4_94 :
    b6q1_03bba_odBoxOk 4
      ⟨2811, 2819, 256, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od4_95 :
    b6q1_03bba_odBoxOk 4
      ⟨2819, 2827, 256, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od4_96 :
    b6q1_03bba_odBoxOk 4
      ⟨2827, 2835, 256, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od4_97 :
    b6q1_03bba_odBoxOk 4
      ⟨2835, 2843, 256, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od4_98 :
    b6q1_03bba_odBoxOk 4
      ⟨2843, 2851, 256, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od4_99 :
    b6q1_03bba_odBoxOk 4
      ⟨2851, 2859, 256, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od4_100 :
    b6q1_03bba_odBoxOk 4
      ⟨2859, 2867, 256, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od4_101 :
    b6q1_03bba_odBoxOk 4
      ⟨2867, 2883, 256, 37, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od4_102 :
    b6q1_03bba_odBoxOk 4
      ⟨2883, 2899, 256, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od4_103 :
    b6q1_03bba_odBoxOk 4
      ⟨2899, 2915, 256, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od4_104 :
    b6q1_03bba_odBoxOk 4
      ⟨2915, 2931, 256, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od4_105 :
    b6q1_03bba_odBoxOk 4
      ⟨2931, 2947, 256, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od4_106 :
    b6q1_03bba_odBoxOk 4
      ⟨2947, 2963, 256, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od4_107 :
    b6q1_03bba_odBoxOk 4
      ⟨2963, 2979, 256, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od4_108 :
    b6q1_03bba_odBoxOk 4
      ⟨2979, 2995, 256, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od4_109 :
    b6q1_03bba_odBoxOk 4
      ⟨2995, 3011, 256, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od4_110 :
    b6q1_03bba_odBoxOk 4
      ⟨3011, 3043, 256, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od4_111 :
    b6q1_03bba_odBoxOk 4
      ⟨3043, 3075, 256, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od4_112 :
    b6q1_03bba_odBoxOk 4
      ⟨3075, 3107, 256, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od4_113 :
    b6q1_03bba_odBoxOk 4
      ⟨3107, 3139, 256, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od4_114 :
    b6q1_03bba_odBoxOk 4
      ⟨3139, 3171, 256, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od4_115 :
    b6q1_03bba_odBoxOk 4
      ⟨3171, 3203, 256, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od4_116 :
    b6q1_03bba_odBoxOk 4
      ⟨3203, 3235, 256, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od4_117 :
    b6q1_03bba_odBoxOk 4
      ⟨3235, 3267, 256, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od4_118 :
    b6q1_03bba_odBoxOk 4
      ⟨3267, 3299, 256, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od4_119 :
    b6q1_03bba_odBoxOk 4
      ⟨3299, 3331, 256, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od4_120 :
    b6q1_03bba_odBoxOk 4
      ⟨3331, 3395, 256, 35, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od4_121 :
    b6q1_03bba_odBoxOk 4
      ⟨3395, 3459, 256, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od4_122 :
    b6q1_03bba_odBoxOk 4
      ⟨3459, 3523, 256, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od4_123 :
    b6q1_03bba_odBoxOk 4
      ⟨3523, 3587, 256, 35, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od4_124 :
    b6q1_03bba_odBoxOk 4
      ⟨3587, 3651, 256, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od4_125 :
    b6q1_03bba_odBoxOk 4
      ⟨3651, 3715, 256, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od4_126 :
    b6q1_03bba_odBoxOk 4
      ⟨3715, 3779, 256, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od4_127 :
    b6q1_03bba_odBoxOk 4
      ⟨3779, 3843, 256, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od4_128 :
    b6q1_03bba_odBoxOk 4
      ⟨3843, 3907, 256, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od4_129 :
    b6q1_03bba_odBoxOk 4
      ⟨3907, 3971, 256, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od4_130 :
    b6q1_03bba_odBoxOk 4
      ⟨3971, 4035, 256, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od4_131 :
    b6q1_03bba_odBoxOk 4
      ⟨4035, 4099, 256, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od4_132 :
    b6q1_03bba_odBoxOk 4
      ⟨4099, 4227, 256, 32, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od4_133 :
    b6q1_03bba_odBoxOk 4
      ⟨4227, 4355, 256, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od4_134 :
    b6q1_03bba_odBoxOk 4
      ⟨4355, 4483, 256, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od4_135 :
    b6q1_03bba_odBoxOk 4
      ⟨4483, 4611, 256, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od4_136 :
    b6q1_03bba_odBoxOk 4
      ⟨4611, 4739, 256, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od4_137 :
    b6q1_03bba_odBoxOk 4
      ⟨4739, 4867, 256, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od4_138 :
    b6q1_03bba_odBoxOk 4
      ⟨4867, 4995, 256, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od4_139 :
    b6q1_03bba_odBoxOk 4
      ⟨4995, 5123, 256, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od4_140 :
    b6q1_03bba_odBoxOk 4
      ⟨5123, 5251, 256, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od4_141 :
    b6q1_03bba_odBoxOk 4
      ⟨5251, 5379, 256, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od4_142 :
    b6q1_03bba_odBoxOk 4
      ⟨5379, 5507, 256, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od4_143 :
    b6q1_03bba_odBoxOk 4
      ⟨5507, 5635, 256, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od4_144 :
    b6q1_03bba_odBoxOk 4
      ⟨5635, 5763, 256, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od4_145 :
    b6q1_03bba_odBoxOk 4
      ⟨5763, 5891, 256, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od4_146 :
    b6q1_03bba_odBoxOk 4
      ⟨5891, 6147, 256, 25, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od4_147 :
    b6q1_03bba_odBoxOk 4
      ⟨6147, 6403, 256, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od4_148 :
    b6q1_03bba_odBoxOk 4
      ⟨6403, 6659, 256, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od4_149 :
    b6q1_03bba_odBoxOk 4
      ⟨6659, 6915, 256, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od4_150 :
    b6q1_03bba_odBoxOk 4
      ⟨6915, 7171, 256, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od4_151 :
    b6q1_03bba_odBoxOk 4
      ⟨7171, 7427, 256, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od4_152 :
    b6q1_03bba_odBoxOk 4
      ⟨7427, 7683, 256, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od4_153 :
    b6q1_03bba_odBoxOk 4
      ⟨7683, 7939, 256, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od4_154 :
    b6q1_03bba_odBoxOk 4
      ⟨7939, 8195, 256, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od4_155 :
    b6q1_03bba_odBoxOk 4
      ⟨8195, 8451, 256, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od4_156 :
    b6q1_03bba_odBoxOk 4
      ⟨8451, 8707, 256, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od4_157 :
    b6q1_03bba_odBoxOk 4
      ⟨8707, 8963, 256, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od4_158 :
    b6q1_03bba_odBoxOk 4
      ⟨8963, 9219, 256, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od4_159 :
    b6q1_03bba_odBoxOk 4
      ⟨9219, 9475, 256, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od4_160 :
    b6q1_03bba_odBoxOk 4
      ⟨9475, 9987, 256, 11, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od4_161 :
    b6q1_03bba_odBoxOk 4
      ⟨9987, 10499, 256, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od4_162 :
    b6q1_03bba_odBoxOk 4
      ⟨10499, 11011, 256, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od4_163 :
    b6q1_03bba_odBoxOk 4
      ⟨11011, 11523, 256, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od4_164 :
    b6q1_03bba_odBoxOk 4
      ⟨23046, 23811, 512, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od4_165 :
    b6q1_03bba_odBoxOk 4
      ⟨23811, 24576, 512, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od4_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6q1_03bba_pPos b6q1_03bba_pNeg b6q1_03bba_pPosCol b6q1_03bba_pNegCol
      20729 20736 55840 55850 40000 4
      48 1
      2115 256 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6q1_03bba_pPos b6q1_03bba_pNeg b6q1_03bba_pPosCol b6q1_03bba_pNegCol
      20729 20736 55840 55850 40000 4
      48 1
      5 1 (b6q1_03bba_od4_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od4_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od4_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od4_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od4_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od4_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od4_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od4_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od4_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od4_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od4_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od4_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od4_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od4_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od4_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od4_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od4_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od4_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od4_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od4_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od4_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od4_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od4_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od4_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od4_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od4_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od4_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od4_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od4_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od4_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od4_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od4_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od4_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od4_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od4_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od4_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od4_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od4_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od4_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od4_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od4_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od4_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od4_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od4_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od4_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od4_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od4_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od4_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od4_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od4_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od4_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od4_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od4_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od4_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od4_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od4_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od4_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od4_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od4_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od4_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od4_59 <|
  hr
private theorem b6q1_03bba_od4_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6q1_03bba_pPos b6q1_03bba_pNeg b6q1_03bba_pPosCol b6q1_03bba_pNegCol
      20729 20736 55840 55850 40000 4
      48 1
      3331 256 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6q1_03bba_pPos b6q1_03bba_pNeg b6q1_03bba_pPosCol b6q1_03bba_pNegCol
      20729 20736 55840 55850 40000 4
      48 1
      2115 256 (b6q1_03bba_od4_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od4_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od4_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od4_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od4_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od4_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od4_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od4_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od4_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od4_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od4_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od4_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od4_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od4_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od4_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od4_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od4_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od4_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od4_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od4_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od4_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od4_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od4_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od4_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od4_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od4_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od4_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od4_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od4_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od4_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od4_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od4_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od4_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od4_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od4_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od4_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od4_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od4_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od4_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od4_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od4_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od4_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od4_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od4_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od4_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od4_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od4_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od4_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od4_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od4_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od4_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od4_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od4_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od4_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od4_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od4_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od4_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od4_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od4_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od4_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od4_119 <|
  hr
private theorem b6q1_03bba_od4_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6q1_03bba_pPos b6q1_03bba_pNeg b6q1_03bba_pPosCol b6q1_03bba_pNegCol
      20729 20736 55840 55850 40000 4
      48 1
      3331 256 b6q1_03bba_od4_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od4_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od4_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od4_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od4_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od4_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od4_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od4_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od4_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od4_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od4_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od4_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od4_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od4_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od4_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od4_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od4_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od4_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od4_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od4_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od4_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od4_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od4_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od4_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od4_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od4_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od4_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od4_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od4_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od4_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od4_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od4_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od4_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od4_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od4_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od4_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od4_155 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od4_156 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od4_157 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od4_158 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od4_159 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od4_160 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od4_161 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od4_162 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od4_163 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od4_164 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od4_165 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem b6q1_03bba_od4_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6q1_03bba_pPos b6q1_03bba_pNeg b6q1_03bba_pPosCol b6q1_03bba_pNegCol
      20729 20736 55840 55850 40000 4
      48 1
      5 1 b6q1_03bba_od4_boxes = true :=
  b6q1_03bba_od4_ok_s0 <|
  b6q1_03bba_od4_ok_s1 <|
  b6q1_03bba_od4_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
