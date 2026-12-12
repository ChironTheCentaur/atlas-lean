/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM8B14bCore

/-!
# Mixed Odd Chunk 4 for `[0.515,0.516]x[1.3525,1.355]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [4..4]` for `m8b_14b` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m8b_14b_od4_0 :
    m8b_14b_odBoxOk 4
      ⟨80, 81, 16, 43, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_14b_od4_1 :
    m8b_14b_odBoxOk 4
      ⟨81, 82, 16, 43, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_14b_od4_2 :
    m8b_14b_odBoxOk 4
      ⟨82, 83, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_14b_od4_3 :
    m8b_14b_odBoxOk 4
      ⟨83, 84, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_14b_od4_4 :
    m8b_14b_odBoxOk 4
      ⟨84, 85, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_14b_od4_5 :
    m8b_14b_odBoxOk 4
      ⟨85, 86, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_14b_od4_6 :
    m8b_14b_odBoxOk 4
      ⟨86, 87, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_14b_od4_7 :
    m8b_14b_odBoxOk 4
      ⟨87, 88, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_14b_od4_8 :
    m8b_14b_odBoxOk 4
      ⟨88, 89, 16, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_14b_od4_9 :
    m8b_14b_odBoxOk 4
      ⟨89, 90, 16, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_14b_od4_10 :
    m8b_14b_odBoxOk 4
      ⟨90, 91, 16, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_14b_od4_11 :
    m8b_14b_odBoxOk 4
      ⟨182, 183, 32, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_14b_od4_12 :
    m8b_14b_odBoxOk 4
      ⟨183, 184, 32, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_14b_od4_13 :
    m8b_14b_odBoxOk 4
      ⟨184, 185, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_14b_od4_14 :
    m8b_14b_odBoxOk 4
      ⟨185, 186, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_14b_od4_15 :
    m8b_14b_odBoxOk 4
      ⟨186, 187, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_14b_od4_16 :
    m8b_14b_odBoxOk 4
      ⟨187, 188, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_14b_od4_17 :
    m8b_14b_odBoxOk 4
      ⟨188, 189, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_14b_od4_18 :
    m8b_14b_odBoxOk 4
      ⟨189, 190, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_14b_od4_19 :
    m8b_14b_odBoxOk 4
      ⟨190, 191, 32, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_14b_od4_20 :
    m8b_14b_odBoxOk 4
      ⟨382, 383, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_14b_od4_21 :
    m8b_14b_odBoxOk 4
      ⟨383, 384, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_14b_od4_22 :
    m8b_14b_odBoxOk 4
      ⟨384, 385, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_14b_od4_23 :
    m8b_14b_odBoxOk 4
      ⟨385, 386, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_14b_od4_24 :
    m8b_14b_odBoxOk 4
      ⟨386, 387, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_14b_od4_25 :
    m8b_14b_odBoxOk 4
      ⟨774, 775, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_14b_od4_26 :
    m8b_14b_odBoxOk 4
      ⟨775, 776, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_14b_od4_27 :
    m8b_14b_odBoxOk 4
      ⟨776, 777, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_14b_od4_28 :
    m8b_14b_odBoxOk 4
      ⟨777, 778, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_14b_od4_29 :
    m8b_14b_odBoxOk 4
      ⟨778, 779, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_14b_od4_30 :
    m8b_14b_odBoxOk 4
      ⟨1558, 1559, 256, 48, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_14b_od4_31 :
    m8b_14b_odBoxOk 4
      ⟨1559, 1560, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_14b_od4_32 :
    m8b_14b_odBoxOk 4
      ⟨1560, 1561, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_14b_od4_33 :
    m8b_14b_odBoxOk 4
      ⟨1561, 1562, 256, 48, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_14b_od4_34 :
    m8b_14b_odBoxOk 4
      ⟨1562, 1563, 256, 48, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_14b_od4_35 :
    m8b_14b_odBoxOk 4
      ⟨1563, 1564, 256, 48, 16, 2, false⟩ = true := by
  decide +kernel
private theorem m8b_14b_od4_36 :
    m8b_14b_odBoxOk 4
      ⟨1564, 1565, 256, 48, 16, 2, false⟩ = true := by
  decide +kernel
private theorem m8b_14b_od4_37 :
    m8b_14b_odBoxOk 4
      ⟨1565, 1566, 256, 48, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_14b_od4_38 :
    m8b_14b_odBoxOk 4
      ⟨1566, 1567, 256, 48, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_14b_od4_39 :
    m8b_14b_odBoxOk 4
      ⟨1567, 1568, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_14b_od4_40 :
    m8b_14b_odBoxOk 4
      ⟨1568, 1569, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_14b_od4_41 :
    m8b_14b_odBoxOk 4
      ⟨1569, 1571, 256, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_14b_od4_42 :
    m8b_14b_odBoxOk 4
      ⟨1571, 1573, 256, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_14b_od4_43 :
    m8b_14b_odBoxOk 4
      ⟨1573, 1575, 256, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_14b_od4_44 :
    m8b_14b_odBoxOk 4
      ⟨1575, 1577, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_14b_od4_45 :
    m8b_14b_odBoxOk 4
      ⟨1577, 1581, 256, 42, 15, 2, false⟩ = true := by
  decide +kernel
private theorem m8b_14b_od4_46 :
    m8b_14b_odBoxOk 4
      ⟨1581, 1585, 256, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_14b_od4_47 :
    m8b_14b_odBoxOk 4
      ⟨1585, 1589, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_14b_od4_48 :
    m8b_14b_odBoxOk 4
      ⟨1589, 1593, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_14b_od4_49 :
    m8b_14b_odBoxOk 4
      ⟨1593, 1597, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_14b_od4_50 :
    m8b_14b_odBoxOk 4
      ⟨1597, 1601, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_14b_od4_51 :
    m8b_14b_odBoxOk 4
      ⟨1601, 1605, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_14b_od4_52 :
    m8b_14b_odBoxOk 4
      ⟨1605, 1613, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_14b_od4_53 :
    m8b_14b_odBoxOk 4
      ⟨1613, 1621, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_14b_od4_54 :
    m8b_14b_odBoxOk 4
      ⟨1621, 1629, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_14b_od4_55 :
    m8b_14b_odBoxOk 4
      ⟨1629, 1637, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_14b_od4_56 :
    m8b_14b_odBoxOk 4
      ⟨1637, 1645, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_14b_od4_57 :
    m8b_14b_odBoxOk 4
      ⟨1645, 1653, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_14b_od4_58 :
    m8b_14b_odBoxOk 4
      ⟨1653, 1661, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_14b_od4_59 :
    m8b_14b_odBoxOk 4
      ⟨1661, 1669, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_14b_od4_60 :
    m8b_14b_odBoxOk 4
      ⟨1669, 1677, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_14b_od4_61 :
    m8b_14b_odBoxOk 4
      ⟨1677, 1685, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_14b_od4_62 :
    m8b_14b_odBoxOk 4
      ⟨1685, 1701, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_14b_od4_63 :
    m8b_14b_odBoxOk 4
      ⟨1701, 1717, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_14b_od4_64 :
    m8b_14b_odBoxOk 4
      ⟨1717, 1733, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_14b_od4_65 :
    m8b_14b_odBoxOk 4
      ⟨1733, 1749, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_14b_od4_66 :
    m8b_14b_odBoxOk 4
      ⟨1749, 1765, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_14b_od4_67 :
    m8b_14b_odBoxOk 4
      ⟨1765, 1781, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_14b_od4_68 :
    m8b_14b_odBoxOk 4
      ⟨1781, 1797, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_14b_od4_69 :
    m8b_14b_odBoxOk 4
      ⟨1797, 1813, 256, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_14b_od4_70 :
    m8b_14b_odBoxOk 4
      ⟨1813, 1829, 256, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_14b_od4_71 :
    m8b_14b_odBoxOk 4
      ⟨1829, 1845, 256, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_14b_od4_72 :
    m8b_14b_odBoxOk 4
      ⟨1845, 1861, 256, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_14b_od4_73 :
    m8b_14b_odBoxOk 4
      ⟨1861, 1877, 256, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_14b_od4_74 :
    m8b_14b_odBoxOk 4
      ⟨1877, 1893, 256, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_14b_od4_75 :
    m8b_14b_odBoxOk 4
      ⟨1893, 1909, 256, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_14b_od4_76 :
    m8b_14b_odBoxOk 4
      ⟨1909, 1925, 256, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_14b_od4_77 :
    m8b_14b_odBoxOk 4
      ⟨1925, 1941, 256, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_14b_od4_78 :
    m8b_14b_odBoxOk 4
      ⟨1941, 1957, 256, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_14b_od4_79 :
    m8b_14b_odBoxOk 4
      ⟨1957, 1973, 256, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_14b_od4_80 :
    m8b_14b_odBoxOk 4
      ⟨1973, 1989, 256, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_14b_od4_81 :
    m8b_14b_odBoxOk 4
      ⟨1989, 2005, 256, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_14b_od4_82 :
    m8b_14b_odBoxOk 4
      ⟨2005, 2021, 256, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_14b_od4_83 :
    m8b_14b_odBoxOk 4
      ⟨2021, 2037, 256, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_14b_od4_84 :
    m8b_14b_odBoxOk 4
      ⟨2037, 2069, 256, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_14b_od4_85 :
    m8b_14b_odBoxOk 4
      ⟨2069, 2101, 256, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_14b_od4_86 :
    m8b_14b_odBoxOk 4
      ⟨2101, 2133, 256, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_14b_od4_87 :
    m8b_14b_odBoxOk 4
      ⟨2133, 2165, 256, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_14b_od4_88 :
    m8b_14b_odBoxOk 4
      ⟨2165, 2197, 256, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_14b_od4_89 :
    m8b_14b_odBoxOk 4
      ⟨2197, 2229, 256, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_14b_od4_90 :
    m8b_14b_odBoxOk 4
      ⟨2229, 2261, 256, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_14b_od4_91 :
    m8b_14b_odBoxOk 4
      ⟨2261, 2293, 256, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_14b_od4_92 :
    m8b_14b_odBoxOk 4
      ⟨2293, 2325, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_14b_od4_93 :
    m8b_14b_odBoxOk 4
      ⟨2325, 2357, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_14b_od4_94 :
    m8b_14b_odBoxOk 4
      ⟨2357, 2389, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_14b_od4_95 :
    m8b_14b_odBoxOk 4
      ⟨2389, 2421, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_14b_od4_96 :
    m8b_14b_odBoxOk 4
      ⟨2421, 2453, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_14b_od4_97 :
    m8b_14b_odBoxOk 4
      ⟨2453, 2485, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_14b_od4_98 :
    m8b_14b_odBoxOk 4
      ⟨2485, 2517, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_14b_od4_99 :
    m8b_14b_odBoxOk 4
      ⟨2517, 2549, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_14b_od4_100 :
    m8b_14b_odBoxOk 4
      ⟨2549, 2581, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_14b_od4_101 :
    m8b_14b_odBoxOk 4
      ⟨2581, 2613, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_14b_od4_102 :
    m8b_14b_odBoxOk 4
      ⟨2613, 2645, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_14b_od4_103 :
    m8b_14b_odBoxOk 4
      ⟨2645, 2677, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_14b_od4_104 :
    m8b_14b_odBoxOk 4
      ⟨2677, 2709, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_14b_od4_105 :
    m8b_14b_odBoxOk 4
      ⟨2709, 2741, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_14b_od4_106 :
    m8b_14b_odBoxOk 4
      ⟨2741, 2773, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_14b_od4_107 :
    m8b_14b_odBoxOk 4
      ⟨2773, 2805, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_14b_od4_108 :
    m8b_14b_odBoxOk 4
      ⟨2805, 2837, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_14b_od4_109 :
    m8b_14b_odBoxOk 4
      ⟨2837, 2869, 256, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_14b_od4_110 :
    m8b_14b_odBoxOk 4
      ⟨2869, 2901, 256, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_14b_od4_111 :
    m8b_14b_odBoxOk 4
      ⟨2901, 2933, 256, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_14b_od4_112 :
    m8b_14b_odBoxOk 4
      ⟨2933, 2965, 256, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_14b_od4_113 :
    m8b_14b_odBoxOk 4
      ⟨2965, 2997, 256, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_14b_od4_114 :
    m8b_14b_odBoxOk 4
      ⟨2997, 3029, 256, 37, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_14b_od4_115 :
    m8b_14b_odBoxOk 4
      ⟨3029, 3061, 256, 37, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_14b_od4_116 :
    m8b_14b_odBoxOk 4
      ⟨3061, 3093, 256, 37, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_14b_od4_117 :
    m8b_14b_odBoxOk 4
      ⟨3093, 3125, 256, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_14b_od4_118 :
    m8b_14b_odBoxOk 4
      ⟨3125, 3157, 256, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_14b_od4_119 :
    m8b_14b_odBoxOk 4
      ⟨3157, 3189, 256, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_14b_od4_120 :
    m8b_14b_odBoxOk 4
      ⟨3189, 3221, 256, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_14b_od4_121 :
    m8b_14b_odBoxOk 4
      ⟨3221, 3285, 256, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_14b_od4_122 :
    m8b_14b_odBoxOk 4
      ⟨3285, 3349, 256, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_14b_od4_123 :
    m8b_14b_odBoxOk 4
      ⟨3349, 3413, 256, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_14b_od4_124 :
    m8b_14b_odBoxOk 4
      ⟨3413, 3477, 256, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_14b_od4_125 :
    m8b_14b_odBoxOk 4
      ⟨3477, 3541, 256, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_14b_od4_126 :
    m8b_14b_odBoxOk 4
      ⟨3541, 3605, 256, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_14b_od4_127 :
    m8b_14b_odBoxOk 4
      ⟨3605, 3669, 256, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_14b_od4_128 :
    m8b_14b_odBoxOk 4
      ⟨3669, 3733, 256, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_14b_od4_129 :
    m8b_14b_odBoxOk 4
      ⟨3733, 3797, 256, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_14b_od4_130 :
    m8b_14b_odBoxOk 4
      ⟨3797, 3861, 256, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_14b_od4_131 :
    m8b_14b_odBoxOk 4
      ⟨3861, 3925, 256, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_14b_od4_132 :
    m8b_14b_odBoxOk 4
      ⟨3925, 3989, 256, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_14b_od4_133 :
    m8b_14b_odBoxOk 4
      ⟨3989, 4053, 256, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_14b_od4_134 :
    m8b_14b_odBoxOk 4
      ⟨4053, 4117, 256, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_14b_od4_135 :
    m8b_14b_odBoxOk 4
      ⟨4117, 4181, 256, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_14b_od4_136 :
    m8b_14b_odBoxOk 4
      ⟨4181, 4245, 256, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_14b_od4_137 :
    m8b_14b_odBoxOk 4
      ⟨4245, 4309, 256, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_14b_od4_138 :
    m8b_14b_odBoxOk 4
      ⟨4309, 4437, 256, 32, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_14b_od4_139 :
    m8b_14b_odBoxOk 4
      ⟨4437, 4565, 256, 31, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_14b_od4_140 :
    m8b_14b_odBoxOk 4
      ⟨4565, 4693, 256, 31, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_14b_od4_141 :
    m8b_14b_odBoxOk 4
      ⟨4693, 4821, 256, 30, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_14b_od4_142 :
    m8b_14b_odBoxOk 4
      ⟨4821, 4949, 256, 30, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_14b_od4_143 :
    m8b_14b_odBoxOk 4
      ⟨4949, 5077, 256, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_14b_od4_144 :
    m8b_14b_odBoxOk 4
      ⟨5077, 5205, 256, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_14b_od4_145 :
    m8b_14b_odBoxOk 4
      ⟨5205, 5333, 256, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_14b_od4_146 :
    m8b_14b_odBoxOk 4
      ⟨5333, 5461, 256, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_14b_od4_147 :
    m8b_14b_odBoxOk 4
      ⟨5461, 5589, 256, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_14b_od4_148 :
    m8b_14b_odBoxOk 4
      ⟨5589, 5717, 256, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_14b_od4_149 :
    m8b_14b_odBoxOk 4
      ⟨5717, 5845, 256, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_14b_od4_150 :
    m8b_14b_odBoxOk 4
      ⟨5845, 5973, 256, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_14b_od4_151 :
    m8b_14b_odBoxOk 4
      ⟨5973, 6101, 256, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_14b_od4_152 :
    m8b_14b_odBoxOk 4
      ⟨6101, 6229, 256, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_14b_od4_153 :
    m8b_14b_odBoxOk 4
      ⟨6229, 6485, 256, 24, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_14b_od4_154 :
    m8b_14b_odBoxOk 4
      ⟨6485, 6741, 256, 23, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_14b_od4_155 :
    m8b_14b_odBoxOk 4
      ⟨6741, 6997, 256, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_14b_od4_156 :
    m8b_14b_odBoxOk 4
      ⟨6997, 7253, 256, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_14b_od4_157 :
    m8b_14b_odBoxOk 4
      ⟨7253, 7509, 256, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_14b_od4_158 :
    m8b_14b_odBoxOk 4
      ⟨7509, 7765, 256, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_14b_od4_159 :
    m8b_14b_odBoxOk 4
      ⟨7765, 8021, 256, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_14b_od4_160 :
    m8b_14b_odBoxOk 4
      ⟨8021, 8277, 256, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_14b_od4_161 :
    m8b_14b_odBoxOk 4
      ⟨8277, 8533, 256, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_14b_od4_162 :
    m8b_14b_odBoxOk 4
      ⟨8533, 8789, 256, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_14b_od4_163 :
    m8b_14b_odBoxOk 4
      ⟨8789, 9045, 256, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_14b_od4_164 :
    m8b_14b_odBoxOk 4
      ⟨9045, 9301, 256, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_14b_od4_165 :
    m8b_14b_odBoxOk 4
      ⟨9301, 9557, 256, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_14b_od4_166 :
    m8b_14b_odBoxOk 4
      ⟨9557, 9813, 256, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_14b_od4_167 :
    m8b_14b_odBoxOk 4
      ⟨9813, 10069, 256, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_14b_od4_168 :
    m8b_14b_odBoxOk 4
      ⟨10069, 10581, 256, 9, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_14b_od4_169 :
    m8b_14b_odBoxOk 4
      ⟨10581, 11093, 256, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_14b_od4_170 :
    m8b_14b_odBoxOk 4
      ⟨11093, 11605, 256, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_14b_od4_171 :
    m8b_14b_odBoxOk 4
      ⟨23210, 23893, 512, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_14b_od4_172 :
    m8b_14b_odBoxOk 4
      ⟨23893, 24576, 512, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_14b_od4_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_14b_pPos m8b_14b_pNeg m8b_14b_pPosCol m8b_14b_pNegCol
      1030 1032 2705 2710 2000 4
      48 1
      1669 256 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_14b_pPos m8b_14b_pNeg m8b_14b_pPosCol m8b_14b_pNegCol
      1030 1032 2705 2710 2000 4
      48 1
      5 1 (m8b_14b_od4_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_14b_od4_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_14b_od4_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_14b_od4_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_14b_od4_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_14b_od4_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_14b_od4_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_14b_od4_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_14b_od4_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_14b_od4_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_14b_od4_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_14b_od4_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_14b_od4_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_14b_od4_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_14b_od4_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_14b_od4_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_14b_od4_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_14b_od4_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_14b_od4_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_14b_od4_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_14b_od4_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_14b_od4_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_14b_od4_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_14b_od4_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_14b_od4_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_14b_od4_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_14b_od4_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_14b_od4_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_14b_od4_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_14b_od4_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_14b_od4_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_14b_od4_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_14b_od4_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_14b_od4_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_14b_od4_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_14b_od4_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_14b_od4_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_14b_od4_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_14b_od4_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_14b_od4_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_14b_od4_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_14b_od4_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_14b_od4_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_14b_od4_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_14b_od4_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_14b_od4_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_14b_od4_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_14b_od4_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_14b_od4_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_14b_od4_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_14b_od4_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_14b_od4_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_14b_od4_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_14b_od4_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_14b_od4_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_14b_od4_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_14b_od4_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_14b_od4_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_14b_od4_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_14b_od4_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_14b_od4_59 <|
  hr
private theorem m8b_14b_od4_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_14b_pPos m8b_14b_pNeg m8b_14b_pPosCol m8b_14b_pNegCol
      1030 1032 2705 2710 2000 4
      48 1
      3189 256 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_14b_pPos m8b_14b_pNeg m8b_14b_pPosCol m8b_14b_pNegCol
      1030 1032 2705 2710 2000 4
      48 1
      1669 256 (m8b_14b_od4_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_14b_od4_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_14b_od4_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_14b_od4_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_14b_od4_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_14b_od4_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_14b_od4_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_14b_od4_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_14b_od4_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_14b_od4_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_14b_od4_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_14b_od4_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_14b_od4_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_14b_od4_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_14b_od4_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_14b_od4_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_14b_od4_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_14b_od4_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_14b_od4_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_14b_od4_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_14b_od4_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_14b_od4_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_14b_od4_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_14b_od4_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_14b_od4_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_14b_od4_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_14b_od4_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_14b_od4_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_14b_od4_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_14b_od4_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_14b_od4_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_14b_od4_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_14b_od4_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_14b_od4_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_14b_od4_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_14b_od4_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_14b_od4_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_14b_od4_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_14b_od4_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_14b_od4_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_14b_od4_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_14b_od4_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_14b_od4_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_14b_od4_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_14b_od4_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_14b_od4_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_14b_od4_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_14b_od4_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_14b_od4_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_14b_od4_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_14b_od4_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_14b_od4_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_14b_od4_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_14b_od4_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_14b_od4_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_14b_od4_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_14b_od4_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_14b_od4_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_14b_od4_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_14b_od4_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_14b_od4_119 <|
  hr
private theorem m8b_14b_od4_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_14b_pPos m8b_14b_pNeg m8b_14b_pPosCol m8b_14b_pNegCol
      1030 1032 2705 2710 2000 4
      48 1
      3189 256 m8b_14b_od4_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_14b_od4_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_14b_od4_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_14b_od4_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_14b_od4_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_14b_od4_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_14b_od4_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_14b_od4_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_14b_od4_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_14b_od4_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_14b_od4_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_14b_od4_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_14b_od4_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_14b_od4_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_14b_od4_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_14b_od4_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_14b_od4_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_14b_od4_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_14b_od4_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_14b_od4_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_14b_od4_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_14b_od4_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_14b_od4_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_14b_od4_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_14b_od4_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_14b_od4_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_14b_od4_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_14b_od4_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_14b_od4_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_14b_od4_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_14b_od4_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_14b_od4_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_14b_od4_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_14b_od4_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_14b_od4_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_14b_od4_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_14b_od4_155 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_14b_od4_156 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_14b_od4_157 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_14b_od4_158 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_14b_od4_159 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_14b_od4_160 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_14b_od4_161 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_14b_od4_162 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_14b_od4_163 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_14b_od4_164 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_14b_od4_165 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_14b_od4_166 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_14b_od4_167 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_14b_od4_168 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_14b_od4_169 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_14b_od4_170 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_14b_od4_171 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_14b_od4_172 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m8b_14b_od4_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_14b_pPos m8b_14b_pNeg m8b_14b_pPosCol m8b_14b_pNegCol
      1030 1032 2705 2710 2000 4
      48 1
      5 1 m8b_14b_od4_boxes = true :=
  m8b_14b_od4_ok_s0 <|
  m8b_14b_od4_ok_s1 <|
  m8b_14b_od4_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
