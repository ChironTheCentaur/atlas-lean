/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T05U02Core

/-!
# Mixed Odd Chunk 4 for `[0.5165,0.517]x[1.394,1.39425]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [4..4]` for `m9t05u_02` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9t05u_02_od4_0 :
    m9t05u_02_odBoxOk 4
      ⟨320, 321, 64, 43, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9t05u_02_od4_1 :
    m9t05u_02_odBoxOk 4
      ⟨321, 323, 64, 43, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m9t05u_02_od4_2 :
    m9t05u_02_odBoxOk 4
      ⟨323, 327, 64, 43, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9t05u_02_od4_3 :
    m9t05u_02_odBoxOk 4
      ⟨327, 331, 64, 43, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9t05u_02_od4_4 :
    m9t05u_02_odBoxOk 4
      ⟨331, 339, 64, 43, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t05u_02_od4_5 :
    m9t05u_02_odBoxOk 4
      ⟨339, 347, 64, 43, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m9t05u_02_od4_6 :
    m9t05u_02_odBoxOk 4
      ⟨347, 355, 64, 43, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9t05u_02_od4_7 :
    m9t05u_02_odBoxOk 4
      ⟨355, 359, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05u_02_od4_8 :
    m9t05u_02_odBoxOk 4
      ⟨359, 363, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05u_02_od4_9 :
    m9t05u_02_odBoxOk 4
      ⟨363, 367, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05u_02_od4_10 :
    m9t05u_02_odBoxOk 4
      ⟨367, 371, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05u_02_od4_11 :
    m9t05u_02_odBoxOk 4
      ⟨371, 375, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05u_02_od4_12 :
    m9t05u_02_odBoxOk 4
      ⟨375, 377, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05u_02_od4_13 :
    m9t05u_02_odBoxOk 4
      ⟨377, 379, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05u_02_od4_14 :
    m9t05u_02_odBoxOk 4
      ⟨379, 381, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05u_02_od4_15 :
    m9t05u_02_odBoxOk 4
      ⟨381, 383, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05u_02_od4_16 :
    m9t05u_02_odBoxOk 4
      ⟨383, 385, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05u_02_od4_17 :
    m9t05u_02_odBoxOk 4
      ⟨385, 386, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05u_02_od4_18 :
    m9t05u_02_odBoxOk 4
      ⟨386, 387, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05u_02_od4_19 :
    m9t05u_02_odBoxOk 4
      ⟨387, 388, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05u_02_od4_20 :
    m9t05u_02_odBoxOk 4
      ⟨388, 389, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05u_02_od4_21 :
    m9t05u_02_odBoxOk 4
      ⟨389, 390, 64, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05u_02_od4_22 :
    m9t05u_02_odBoxOk 4
      ⟨780, 781, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05u_02_od4_23 :
    m9t05u_02_odBoxOk 4
      ⟨781, 782, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05u_02_od4_24 :
    m9t05u_02_odBoxOk 4
      ⟨782, 783, 128, 42, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05u_02_od4_25 :
    m9t05u_02_odBoxOk 4
      ⟨1566, 1567, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05u_02_od4_26 :
    m9t05u_02_odBoxOk 4
      ⟨1567, 1569, 256, 42, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05u_02_od4_27 :
    m9t05u_02_odBoxOk 4
      ⟨1569, 1571, 256, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05u_02_od4_28 :
    m9t05u_02_odBoxOk 4
      ⟨1571, 1573, 256, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05u_02_od4_29 :
    m9t05u_02_odBoxOk 4
      ⟨1573, 1577, 256, 42, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05u_02_od4_30 :
    m9t05u_02_odBoxOk 4
      ⟨1577, 1581, 256, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05u_02_od4_31 :
    m9t05u_02_odBoxOk 4
      ⟨1581, 1585, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05u_02_od4_32 :
    m9t05u_02_odBoxOk 4
      ⟨1585, 1589, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05u_02_od4_33 :
    m9t05u_02_odBoxOk 4
      ⟨1589, 1597, 256, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05u_02_od4_34 :
    m9t05u_02_odBoxOk 4
      ⟨1597, 1605, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05u_02_od4_35 :
    m9t05u_02_odBoxOk 4
      ⟨1605, 1613, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05u_02_od4_36 :
    m9t05u_02_odBoxOk 4
      ⟨1613, 1621, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05u_02_od4_37 :
    m9t05u_02_odBoxOk 4
      ⟨1621, 1629, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05u_02_od4_38 :
    m9t05u_02_odBoxOk 4
      ⟨1629, 1645, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05u_02_od4_39 :
    m9t05u_02_odBoxOk 4
      ⟨1645, 1661, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05u_02_od4_40 :
    m9t05u_02_odBoxOk 4
      ⟨1661, 1677, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05u_02_od4_41 :
    m9t05u_02_odBoxOk 4
      ⟨1677, 1693, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05u_02_od4_42 :
    m9t05u_02_odBoxOk 4
      ⟨1693, 1709, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05u_02_od4_43 :
    m9t05u_02_odBoxOk 4
      ⟨1709, 1725, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05u_02_od4_44 :
    m9t05u_02_odBoxOk 4
      ⟨1725, 1741, 256, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05u_02_od4_45 :
    m9t05u_02_odBoxOk 4
      ⟨1741, 1773, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05u_02_od4_46 :
    m9t05u_02_odBoxOk 4
      ⟨1773, 1805, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05u_02_od4_47 :
    m9t05u_02_odBoxOk 4
      ⟨1805, 1837, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05u_02_od4_48 :
    m9t05u_02_odBoxOk 4
      ⟨1837, 1869, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05u_02_od4_49 :
    m9t05u_02_odBoxOk 4
      ⟨1869, 1901, 256, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05u_02_od4_50 :
    m9t05u_02_odBoxOk 4
      ⟨1901, 1933, 256, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05u_02_od4_51 :
    m9t05u_02_odBoxOk 4
      ⟨1933, 1965, 256, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05u_02_od4_52 :
    m9t05u_02_odBoxOk 4
      ⟨1965, 1997, 256, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05u_02_od4_53 :
    m9t05u_02_odBoxOk 4
      ⟨1997, 2029, 256, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05u_02_od4_54 :
    m9t05u_02_odBoxOk 4
      ⟨2029, 2061, 256, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05u_02_od4_55 :
    m9t05u_02_odBoxOk 4
      ⟨2061, 2093, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05u_02_od4_56 :
    m9t05u_02_odBoxOk 4
      ⟨2093, 2125, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05u_02_od4_57 :
    m9t05u_02_odBoxOk 4
      ⟨2125, 2157, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05u_02_od4_58 :
    m9t05u_02_odBoxOk 4
      ⟨2157, 2189, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05u_02_od4_59 :
    m9t05u_02_odBoxOk 4
      ⟨2189, 2221, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05u_02_od4_60 :
    m9t05u_02_odBoxOk 4
      ⟨2221, 2253, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05u_02_od4_61 :
    m9t05u_02_odBoxOk 4
      ⟨2253, 2285, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05u_02_od4_62 :
    m9t05u_02_odBoxOk 4
      ⟨2285, 2317, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05u_02_od4_63 :
    m9t05u_02_odBoxOk 4
      ⟨2317, 2349, 256, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05u_02_od4_64 :
    m9t05u_02_odBoxOk 4
      ⟨2349, 2381, 256, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05u_02_od4_65 :
    m9t05u_02_odBoxOk 4
      ⟨2381, 2413, 256, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05u_02_od4_66 :
    m9t05u_02_odBoxOk 4
      ⟨2413, 2445, 256, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05u_02_od4_67 :
    m9t05u_02_odBoxOk 4
      ⟨2445, 2477, 256, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05u_02_od4_68 :
    m9t05u_02_odBoxOk 4
      ⟨2477, 2509, 256, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05u_02_od4_69 :
    m9t05u_02_odBoxOk 4
      ⟨2509, 2541, 256, 39, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05u_02_od4_70 :
    m9t05u_02_odBoxOk 4
      ⟨2541, 2557, 256, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05u_02_od4_71 :
    m9t05u_02_odBoxOk 4
      ⟨2557, 2573, 256, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05u_02_od4_72 :
    m9t05u_02_odBoxOk 4
      ⟨2573, 2589, 256, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05u_02_od4_73 :
    m9t05u_02_odBoxOk 4
      ⟨2589, 2605, 256, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05u_02_od4_74 :
    m9t05u_02_odBoxOk 4
      ⟨2605, 2621, 256, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05u_02_od4_75 :
    m9t05u_02_odBoxOk 4
      ⟨2621, 2637, 256, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05u_02_od4_76 :
    m9t05u_02_odBoxOk 4
      ⟨2637, 2653, 256, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05u_02_od4_77 :
    m9t05u_02_odBoxOk 4
      ⟨2653, 2669, 256, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05u_02_od4_78 :
    m9t05u_02_odBoxOk 4
      ⟨2669, 2677, 256, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05u_02_od4_79 :
    m9t05u_02_odBoxOk 4
      ⟨2677, 2685, 256, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05u_02_od4_80 :
    m9t05u_02_odBoxOk 4
      ⟨2685, 2693, 256, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05u_02_od4_81 :
    m9t05u_02_odBoxOk 4
      ⟨2693, 2701, 256, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05u_02_od4_82 :
    m9t05u_02_odBoxOk 4
      ⟨2701, 2709, 256, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05u_02_od4_83 :
    m9t05u_02_odBoxOk 4
      ⟨2709, 2717, 256, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05u_02_od4_84 :
    m9t05u_02_odBoxOk 4
      ⟨2717, 2725, 256, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05u_02_od4_85 :
    m9t05u_02_odBoxOk 4
      ⟨2725, 2733, 256, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05u_02_od4_86 :
    m9t05u_02_odBoxOk 4
      ⟨2733, 2741, 256, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05u_02_od4_87 :
    m9t05u_02_odBoxOk 4
      ⟨2741, 2749, 256, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05u_02_od4_88 :
    m9t05u_02_odBoxOk 4
      ⟨2749, 2757, 256, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05u_02_od4_89 :
    m9t05u_02_odBoxOk 4
      ⟨2757, 2765, 256, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05u_02_od4_90 :
    m9t05u_02_odBoxOk 4
      ⟨2765, 2773, 256, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05u_02_od4_91 :
    m9t05u_02_odBoxOk 4
      ⟨2773, 2781, 256, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05u_02_od4_92 :
    m9t05u_02_odBoxOk 4
      ⟨2781, 2797, 256, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05u_02_od4_93 :
    m9t05u_02_odBoxOk 4
      ⟨2797, 2813, 256, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05u_02_od4_94 :
    m9t05u_02_odBoxOk 4
      ⟨2813, 2829, 256, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05u_02_od4_95 :
    m9t05u_02_odBoxOk 4
      ⟨2829, 2845, 256, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05u_02_od4_96 :
    m9t05u_02_odBoxOk 4
      ⟨2845, 2861, 256, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05u_02_od4_97 :
    m9t05u_02_odBoxOk 4
      ⟨2861, 2877, 256, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05u_02_od4_98 :
    m9t05u_02_odBoxOk 4
      ⟨2877, 2893, 256, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05u_02_od4_99 :
    m9t05u_02_odBoxOk 4
      ⟨2893, 2925, 256, 37, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05u_02_od4_100 :
    m9t05u_02_odBoxOk 4
      ⟨2925, 2957, 256, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05u_02_od4_101 :
    m9t05u_02_odBoxOk 4
      ⟨2957, 2989, 256, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05u_02_od4_102 :
    m9t05u_02_odBoxOk 4
      ⟨2989, 3021, 256, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05u_02_od4_103 :
    m9t05u_02_odBoxOk 4
      ⟨3021, 3053, 256, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05u_02_od4_104 :
    m9t05u_02_odBoxOk 4
      ⟨3053, 3085, 256, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05u_02_od4_105 :
    m9t05u_02_odBoxOk 4
      ⟨3085, 3117, 256, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05u_02_od4_106 :
    m9t05u_02_odBoxOk 4
      ⟨3117, 3149, 256, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05u_02_od4_107 :
    m9t05u_02_odBoxOk 4
      ⟨3149, 3181, 256, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05u_02_od4_108 :
    m9t05u_02_odBoxOk 4
      ⟨3181, 3245, 256, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05u_02_od4_109 :
    m9t05u_02_odBoxOk 4
      ⟨3245, 3309, 256, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05u_02_od4_110 :
    m9t05u_02_odBoxOk 4
      ⟨3309, 3373, 256, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05u_02_od4_111 :
    m9t05u_02_odBoxOk 4
      ⟨3373, 3437, 256, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05u_02_od4_112 :
    m9t05u_02_odBoxOk 4
      ⟨3437, 3501, 256, 35, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05u_02_od4_113 :
    m9t05u_02_odBoxOk 4
      ⟨3501, 3565, 256, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05u_02_od4_114 :
    m9t05u_02_odBoxOk 4
      ⟨3565, 3629, 256, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05u_02_od4_115 :
    m9t05u_02_odBoxOk 4
      ⟨3629, 3693, 256, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05u_02_od4_116 :
    m9t05u_02_odBoxOk 4
      ⟨3693, 3757, 256, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05u_02_od4_117 :
    m9t05u_02_odBoxOk 4
      ⟨3757, 3821, 256, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05u_02_od4_118 :
    m9t05u_02_odBoxOk 4
      ⟨3821, 3949, 256, 34, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05u_02_od4_119 :
    m9t05u_02_odBoxOk 4
      ⟨3949, 4077, 256, 33, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05u_02_od4_120 :
    m9t05u_02_odBoxOk 4
      ⟨4077, 4205, 256, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05u_02_od4_121 :
    m9t05u_02_odBoxOk 4
      ⟨4205, 4333, 256, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05u_02_od4_122 :
    m9t05u_02_odBoxOk 4
      ⟨4333, 4461, 256, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05u_02_od4_123 :
    m9t05u_02_odBoxOk 4
      ⟨4461, 4589, 256, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05u_02_od4_124 :
    m9t05u_02_odBoxOk 4
      ⟨4589, 4717, 256, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05u_02_od4_125 :
    m9t05u_02_odBoxOk 4
      ⟨4717, 4845, 256, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05u_02_od4_126 :
    m9t05u_02_odBoxOk 4
      ⟨4845, 4973, 256, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05u_02_od4_127 :
    m9t05u_02_odBoxOk 4
      ⟨4973, 5101, 256, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05u_02_od4_128 :
    m9t05u_02_odBoxOk 4
      ⟨5101, 5229, 256, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05u_02_od4_129 :
    m9t05u_02_odBoxOk 4
      ⟨5229, 5357, 256, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05u_02_od4_130 :
    m9t05u_02_odBoxOk 4
      ⟨5357, 5485, 256, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05u_02_od4_131 :
    m9t05u_02_odBoxOk 4
      ⟨5485, 5741, 256, 27, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05u_02_od4_132 :
    m9t05u_02_odBoxOk 4
      ⟨5741, 5997, 256, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05u_02_od4_133 :
    m9t05u_02_odBoxOk 4
      ⟨5997, 6253, 256, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05u_02_od4_134 :
    m9t05u_02_odBoxOk 4
      ⟨6253, 6509, 256, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05u_02_od4_135 :
    m9t05u_02_odBoxOk 4
      ⟨6509, 6765, 256, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05u_02_od4_136 :
    m9t05u_02_odBoxOk 4
      ⟨6765, 7021, 256, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05u_02_od4_137 :
    m9t05u_02_odBoxOk 4
      ⟨7021, 7277, 256, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05u_02_od4_138 :
    m9t05u_02_odBoxOk 4
      ⟨7277, 7533, 256, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05u_02_od4_139 :
    m9t05u_02_odBoxOk 4
      ⟨7533, 7789, 256, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05u_02_od4_140 :
    m9t05u_02_odBoxOk 4
      ⟨7789, 8045, 256, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05u_02_od4_141 :
    m9t05u_02_odBoxOk 4
      ⟨8045, 8301, 256, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05u_02_od4_142 :
    m9t05u_02_odBoxOk 4
      ⟨8301, 8557, 256, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05u_02_od4_143 :
    m9t05u_02_odBoxOk 4
      ⟨8557, 8813, 256, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05u_02_od4_144 :
    m9t05u_02_odBoxOk 4
      ⟨8813, 9069, 256, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05u_02_od4_145 :
    m9t05u_02_odBoxOk 4
      ⟨9069, 9581, 256, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05u_02_od4_146 :
    m9t05u_02_odBoxOk 4
      ⟨9581, 10093, 256, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05u_02_od4_147 :
    m9t05u_02_odBoxOk 4
      ⟨10093, 10605, 256, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05u_02_od4_148 :
    m9t05u_02_odBoxOk 4
      ⟨10605, 11117, 256, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05u_02_od4_149 :
    m9t05u_02_odBoxOk 4
      ⟨11117, 11629, 256, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05u_02_od4_150 :
    m9t05u_02_odBoxOk 4
      ⟨11629, 12288, 256, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05u_02_od4_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t05u_02_pPos m9t05u_02_pNeg m9t05u_02_pPosCol m9t05u_02_pNegCol
      2066 2068 5576 5577 4000 4
      48 1
      2221 256 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t05u_02_pPos m9t05u_02_pNeg m9t05u_02_pPosCol m9t05u_02_pNegCol
      2066 2068 5576 5577 4000 4
      48 1
      5 1 (m9t05u_02_od4_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_od4_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_od4_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_od4_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_od4_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_od4_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_od4_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_od4_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_od4_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_od4_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_od4_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_od4_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_od4_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_od4_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_od4_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_od4_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_od4_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_od4_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_od4_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_od4_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_od4_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_od4_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_od4_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_od4_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_od4_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_od4_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_od4_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_od4_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_od4_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_od4_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_od4_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_od4_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_od4_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_od4_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_od4_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_od4_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_od4_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_od4_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_od4_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_od4_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_od4_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_od4_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_od4_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_od4_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_od4_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_od4_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_od4_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_od4_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_od4_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_od4_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_od4_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_od4_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_od4_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_od4_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_od4_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_od4_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_od4_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_od4_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_od4_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_od4_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_od4_59 <|
  hr
private theorem m9t05u_02_od4_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t05u_02_pPos m9t05u_02_pNeg m9t05u_02_pPosCol m9t05u_02_pNegCol
      2066 2068 5576 5577 4000 4
      48 1
      4077 256 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t05u_02_pPos m9t05u_02_pNeg m9t05u_02_pPosCol m9t05u_02_pNegCol
      2066 2068 5576 5577 4000 4
      48 1
      2221 256 (m9t05u_02_od4_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_od4_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_od4_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_od4_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_od4_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_od4_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_od4_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_od4_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_od4_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_od4_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_od4_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_od4_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_od4_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_od4_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_od4_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_od4_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_od4_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_od4_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_od4_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_od4_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_od4_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_od4_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_od4_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_od4_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_od4_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_od4_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_od4_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_od4_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_od4_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_od4_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_od4_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_od4_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_od4_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_od4_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_od4_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_od4_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_od4_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_od4_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_od4_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_od4_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_od4_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_od4_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_od4_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_od4_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_od4_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_od4_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_od4_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_od4_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_od4_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_od4_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_od4_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_od4_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_od4_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_od4_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_od4_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_od4_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_od4_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_od4_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_od4_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_od4_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_od4_119 <|
  hr
private theorem m9t05u_02_od4_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t05u_02_pPos m9t05u_02_pNeg m9t05u_02_pPosCol m9t05u_02_pNegCol
      2066 2068 5576 5577 4000 4
      48 1
      4077 256 m9t05u_02_od4_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_od4_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_od4_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_od4_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_od4_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_od4_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_od4_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_od4_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_od4_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_od4_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_od4_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_od4_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_od4_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_od4_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_od4_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_od4_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_od4_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_od4_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_od4_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_od4_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_od4_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_od4_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_od4_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_od4_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_od4_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_od4_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_od4_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_od4_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_od4_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_od4_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_od4_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_od4_150 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m9t05u_02_od4_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t05u_02_pPos m9t05u_02_pNeg m9t05u_02_pPosCol m9t05u_02_pNegCol
      2066 2068 5576 5577 4000 4
      48 1
      5 1 m9t05u_02_od4_boxes = true :=
  m9t05u_02_od4_ok_s0 <|
  m9t05u_02_od4_ok_s1 <|
  m9t05u_02_od4_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
