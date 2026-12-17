/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9SC06bbabCore

/-!
# Mixed Odd Chunk 4 for `[0.516875,0.517]x[1.377,1.37725]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [4..4]` for `m9sc_06bbab` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9sc_06bbab_od4_0 :
    m9sc_06bbab_odBoxOk 4
      ⟨80, 81, 16, 43, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od4_1 :
    m9sc_06bbab_odBoxOk 4
      ⟨81, 82, 16, 43, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od4_2 :
    m9sc_06bbab_odBoxOk 4
      ⟨82, 83, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od4_3 :
    m9sc_06bbab_odBoxOk 4
      ⟨83, 84, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od4_4 :
    m9sc_06bbab_odBoxOk 4
      ⟨84, 85, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od4_5 :
    m9sc_06bbab_odBoxOk 4
      ⟨85, 86, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od4_6 :
    m9sc_06bbab_odBoxOk 4
      ⟨86, 87, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od4_7 :
    m9sc_06bbab_odBoxOk 4
      ⟨87, 88, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od4_8 :
    m9sc_06bbab_odBoxOk 4
      ⟨88, 89, 16, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od4_9 :
    m9sc_06bbab_odBoxOk 4
      ⟨89, 90, 16, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od4_10 :
    m9sc_06bbab_odBoxOk 4
      ⟨90, 91, 16, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od4_11 :
    m9sc_06bbab_odBoxOk 4
      ⟨91, 92, 16, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od4_12 :
    m9sc_06bbab_odBoxOk 4
      ⟨184, 185, 32, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od4_13 :
    m9sc_06bbab_odBoxOk 4
      ⟨185, 186, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od4_14 :
    m9sc_06bbab_odBoxOk 4
      ⟨186, 187, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od4_15 :
    m9sc_06bbab_odBoxOk 4
      ⟨187, 188, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od4_16 :
    m9sc_06bbab_odBoxOk 4
      ⟨188, 189, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od4_17 :
    m9sc_06bbab_odBoxOk 4
      ⟨189, 190, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od4_18 :
    m9sc_06bbab_odBoxOk 4
      ⟨190, 191, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od4_19 :
    m9sc_06bbab_odBoxOk 4
      ⟨191, 192, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od4_20 :
    m9sc_06bbab_odBoxOk 4
      ⟨384, 385, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od4_21 :
    m9sc_06bbab_odBoxOk 4
      ⟨385, 386, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od4_22 :
    m9sc_06bbab_odBoxOk 4
      ⟨386, 387, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od4_23 :
    m9sc_06bbab_odBoxOk 4
      ⟨387, 388, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od4_24 :
    m9sc_06bbab_odBoxOk 4
      ⟨388, 389, 64, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od4_25 :
    m9sc_06bbab_odBoxOk 4
      ⟨778, 779, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od4_26 :
    m9sc_06bbab_odBoxOk 4
      ⟨779, 780, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od4_27 :
    m9sc_06bbab_odBoxOk 4
      ⟨780, 781, 128, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od4_28 :
    m9sc_06bbab_odBoxOk 4
      ⟨1562, 1563, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od4_29 :
    m9sc_06bbab_odBoxOk 4
      ⟨1563, 1564, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od4_30 :
    m9sc_06bbab_odBoxOk 4
      ⟨1564, 1565, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od4_31 :
    m9sc_06bbab_odBoxOk 4
      ⟨1565, 1566, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od4_32 :
    m9sc_06bbab_odBoxOk 4
      ⟨1566, 1567, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od4_33 :
    m9sc_06bbab_odBoxOk 4
      ⟨1567, 1569, 256, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od4_34 :
    m9sc_06bbab_odBoxOk 4
      ⟨1569, 1571, 256, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od4_35 :
    m9sc_06bbab_odBoxOk 4
      ⟨1571, 1573, 256, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od4_36 :
    m9sc_06bbab_odBoxOk 4
      ⟨1573, 1577, 256, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od4_37 :
    m9sc_06bbab_odBoxOk 4
      ⟨1577, 1581, 256, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od4_38 :
    m9sc_06bbab_odBoxOk 4
      ⟨1581, 1585, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od4_39 :
    m9sc_06bbab_odBoxOk 4
      ⟨1585, 1589, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od4_40 :
    m9sc_06bbab_odBoxOk 4
      ⟨1589, 1597, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od4_41 :
    m9sc_06bbab_odBoxOk 4
      ⟨1597, 1605, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od4_42 :
    m9sc_06bbab_odBoxOk 4
      ⟨1605, 1613, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od4_43 :
    m9sc_06bbab_odBoxOk 4
      ⟨1613, 1621, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od4_44 :
    m9sc_06bbab_odBoxOk 4
      ⟨1621, 1629, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od4_45 :
    m9sc_06bbab_odBoxOk 4
      ⟨1629, 1637, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od4_46 :
    m9sc_06bbab_odBoxOk 4
      ⟨1637, 1653, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od4_47 :
    m9sc_06bbab_odBoxOk 4
      ⟨1653, 1669, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od4_48 :
    m9sc_06bbab_odBoxOk 4
      ⟨1669, 1685, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od4_49 :
    m9sc_06bbab_odBoxOk 4
      ⟨1685, 1701, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od4_50 :
    m9sc_06bbab_odBoxOk 4
      ⟨1701, 1717, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od4_51 :
    m9sc_06bbab_odBoxOk 4
      ⟨1717, 1733, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od4_52 :
    m9sc_06bbab_odBoxOk 4
      ⟨1733, 1749, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od4_53 :
    m9sc_06bbab_odBoxOk 4
      ⟨1749, 1765, 256, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od4_54 :
    m9sc_06bbab_odBoxOk 4
      ⟨1765, 1781, 256, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od4_55 :
    m9sc_06bbab_odBoxOk 4
      ⟨1781, 1797, 256, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od4_56 :
    m9sc_06bbab_odBoxOk 4
      ⟨1797, 1813, 256, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od4_57 :
    m9sc_06bbab_odBoxOk 4
      ⟨1813, 1845, 256, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od4_58 :
    m9sc_06bbab_odBoxOk 4
      ⟨1845, 1877, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od4_59 :
    m9sc_06bbab_odBoxOk 4
      ⟨1877, 1909, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od4_60 :
    m9sc_06bbab_odBoxOk 4
      ⟨1909, 1941, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od4_61 :
    m9sc_06bbab_odBoxOk 4
      ⟨1941, 1973, 256, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od4_62 :
    m9sc_06bbab_odBoxOk 4
      ⟨1973, 2005, 256, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od4_63 :
    m9sc_06bbab_odBoxOk 4
      ⟨2005, 2037, 256, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od4_64 :
    m9sc_06bbab_odBoxOk 4
      ⟨2037, 2069, 256, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od4_65 :
    m9sc_06bbab_odBoxOk 4
      ⟨2069, 2101, 256, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od4_66 :
    m9sc_06bbab_odBoxOk 4
      ⟨2101, 2133, 256, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od4_67 :
    m9sc_06bbab_odBoxOk 4
      ⟨2133, 2165, 256, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od4_68 :
    m9sc_06bbab_odBoxOk 4
      ⟨2165, 2197, 256, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od4_69 :
    m9sc_06bbab_odBoxOk 4
      ⟨2197, 2229, 256, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od4_70 :
    m9sc_06bbab_odBoxOk 4
      ⟨2229, 2261, 256, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od4_71 :
    m9sc_06bbab_odBoxOk 4
      ⟨2261, 2293, 256, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od4_72 :
    m9sc_06bbab_odBoxOk 4
      ⟨2293, 2325, 256, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od4_73 :
    m9sc_06bbab_odBoxOk 4
      ⟨2325, 2357, 256, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od4_74 :
    m9sc_06bbab_odBoxOk 4
      ⟨2357, 2389, 256, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od4_75 :
    m9sc_06bbab_odBoxOk 4
      ⟨2389, 2421, 256, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od4_76 :
    m9sc_06bbab_odBoxOk 4
      ⟨2421, 2453, 256, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od4_77 :
    m9sc_06bbab_odBoxOk 4
      ⟨2453, 2485, 256, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od4_78 :
    m9sc_06bbab_odBoxOk 4
      ⟨2485, 2501, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od4_79 :
    m9sc_06bbab_odBoxOk 4
      ⟨2501, 2517, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od4_80 :
    m9sc_06bbab_odBoxOk 4
      ⟨2517, 2533, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od4_81 :
    m9sc_06bbab_odBoxOk 4
      ⟨2533, 2549, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od4_82 :
    m9sc_06bbab_odBoxOk 4
      ⟨2549, 2565, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od4_83 :
    m9sc_06bbab_odBoxOk 4
      ⟨2565, 2581, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od4_84 :
    m9sc_06bbab_odBoxOk 4
      ⟨2581, 2597, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od4_85 :
    m9sc_06bbab_odBoxOk 4
      ⟨2597, 2613, 256, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od4_86 :
    m9sc_06bbab_odBoxOk 4
      ⟨2613, 2629, 256, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od4_87 :
    m9sc_06bbab_odBoxOk 4
      ⟨2629, 2645, 256, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od4_88 :
    m9sc_06bbab_odBoxOk 4
      ⟨2645, 2661, 256, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od4_89 :
    m9sc_06bbab_odBoxOk 4
      ⟨2661, 2677, 256, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od4_90 :
    m9sc_06bbab_odBoxOk 4
      ⟨2677, 2693, 256, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od4_91 :
    m9sc_06bbab_odBoxOk 4
      ⟨2693, 2709, 256, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od4_92 :
    m9sc_06bbab_odBoxOk 4
      ⟨2709, 2725, 256, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od4_93 :
    m9sc_06bbab_odBoxOk 4
      ⟨2725, 2741, 256, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od4_94 :
    m9sc_06bbab_odBoxOk 4
      ⟨2741, 2757, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od4_95 :
    m9sc_06bbab_odBoxOk 4
      ⟨2757, 2773, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od4_96 :
    m9sc_06bbab_odBoxOk 4
      ⟨2773, 2789, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od4_97 :
    m9sc_06bbab_odBoxOk 4
      ⟨2789, 2805, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od4_98 :
    m9sc_06bbab_odBoxOk 4
      ⟨2805, 2821, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od4_99 :
    m9sc_06bbab_odBoxOk 4
      ⟨2821, 2837, 256, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od4_100 :
    m9sc_06bbab_odBoxOk 4
      ⟨2837, 2869, 256, 37, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od4_101 :
    m9sc_06bbab_odBoxOk 4
      ⟨2869, 2901, 256, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od4_102 :
    m9sc_06bbab_odBoxOk 4
      ⟨2901, 2933, 256, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od4_103 :
    m9sc_06bbab_odBoxOk 4
      ⟨2933, 2965, 256, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od4_104 :
    m9sc_06bbab_odBoxOk 4
      ⟨2965, 2997, 256, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od4_105 :
    m9sc_06bbab_odBoxOk 4
      ⟨2997, 3029, 256, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od4_106 :
    m9sc_06bbab_odBoxOk 4
      ⟨3029, 3061, 256, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od4_107 :
    m9sc_06bbab_odBoxOk 4
      ⟨3061, 3093, 256, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od4_108 :
    m9sc_06bbab_odBoxOk 4
      ⟨3093, 3125, 256, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od4_109 :
    m9sc_06bbab_odBoxOk 4
      ⟨3125, 3157, 256, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od4_110 :
    m9sc_06bbab_odBoxOk 4
      ⟨3157, 3189, 256, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od4_111 :
    m9sc_06bbab_odBoxOk 4
      ⟨3189, 3221, 256, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od4_112 :
    m9sc_06bbab_odBoxOk 4
      ⟨3221, 3253, 256, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od4_113 :
    m9sc_06bbab_odBoxOk 4
      ⟨3253, 3317, 256, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od4_114 :
    m9sc_06bbab_odBoxOk 4
      ⟨3317, 3381, 256, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od4_115 :
    m9sc_06bbab_odBoxOk 4
      ⟨3381, 3445, 256, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od4_116 :
    m9sc_06bbab_odBoxOk 4
      ⟨3445, 3509, 256, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od4_117 :
    m9sc_06bbab_odBoxOk 4
      ⟨3509, 3573, 256, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od4_118 :
    m9sc_06bbab_odBoxOk 4
      ⟨3573, 3637, 256, 35, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od4_119 :
    m9sc_06bbab_odBoxOk 4
      ⟨3637, 3701, 256, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od4_120 :
    m9sc_06bbab_odBoxOk 4
      ⟨3701, 3765, 256, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od4_121 :
    m9sc_06bbab_odBoxOk 4
      ⟨3765, 3829, 256, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od4_122 :
    m9sc_06bbab_odBoxOk 4
      ⟨3829, 3893, 256, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od4_123 :
    m9sc_06bbab_odBoxOk 4
      ⟨3893, 3957, 256, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od4_124 :
    m9sc_06bbab_odBoxOk 4
      ⟨3957, 4021, 256, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od4_125 :
    m9sc_06bbab_odBoxOk 4
      ⟨4021, 4149, 256, 33, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od4_126 :
    m9sc_06bbab_odBoxOk 4
      ⟨4149, 4277, 256, 32, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od4_127 :
    m9sc_06bbab_odBoxOk 4
      ⟨4277, 4405, 256, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od4_128 :
    m9sc_06bbab_odBoxOk 4
      ⟨4405, 4533, 256, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od4_129 :
    m9sc_06bbab_odBoxOk 4
      ⟨4533, 4661, 256, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od4_130 :
    m9sc_06bbab_odBoxOk 4
      ⟨4661, 4789, 256, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od4_131 :
    m9sc_06bbab_odBoxOk 4
      ⟨4789, 4917, 256, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od4_132 :
    m9sc_06bbab_odBoxOk 4
      ⟨4917, 5045, 256, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od4_133 :
    m9sc_06bbab_odBoxOk 4
      ⟨5045, 5173, 256, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od4_134 :
    m9sc_06bbab_odBoxOk 4
      ⟨5173, 5301, 256, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od4_135 :
    m9sc_06bbab_odBoxOk 4
      ⟨5301, 5429, 256, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od4_136 :
    m9sc_06bbab_odBoxOk 4
      ⟨5429, 5557, 256, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od4_137 :
    m9sc_06bbab_odBoxOk 4
      ⟨5557, 5685, 256, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od4_138 :
    m9sc_06bbab_odBoxOk 4
      ⟨5685, 5813, 256, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od4_139 :
    m9sc_06bbab_odBoxOk 4
      ⟨5813, 6069, 256, 26, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od4_140 :
    m9sc_06bbab_odBoxOk 4
      ⟨6069, 6325, 256, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od4_141 :
    m9sc_06bbab_odBoxOk 4
      ⟨6325, 6581, 256, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od4_142 :
    m9sc_06bbab_odBoxOk 4
      ⟨6581, 6837, 256, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od4_143 :
    m9sc_06bbab_odBoxOk 4
      ⟨6837, 7093, 256, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od4_144 :
    m9sc_06bbab_odBoxOk 4
      ⟨7093, 7349, 256, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od4_145 :
    m9sc_06bbab_odBoxOk 4
      ⟨7349, 7605, 256, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od4_146 :
    m9sc_06bbab_odBoxOk 4
      ⟨7605, 7861, 256, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od4_147 :
    m9sc_06bbab_odBoxOk 4
      ⟨7861, 8117, 256, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od4_148 :
    m9sc_06bbab_odBoxOk 4
      ⟨8117, 8373, 256, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od4_149 :
    m9sc_06bbab_odBoxOk 4
      ⟨8373, 8629, 256, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od4_150 :
    m9sc_06bbab_odBoxOk 4
      ⟨8629, 8885, 256, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od4_151 :
    m9sc_06bbab_odBoxOk 4
      ⟨8885, 9141, 256, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od4_152 :
    m9sc_06bbab_odBoxOk 4
      ⟨9141, 9397, 256, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od4_153 :
    m9sc_06bbab_odBoxOk 4
      ⟨9397, 9909, 256, 12, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od4_154 :
    m9sc_06bbab_odBoxOk 4
      ⟨9909, 10421, 256, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od4_155 :
    m9sc_06bbab_odBoxOk 4
      ⟨10421, 10933, 256, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od4_156 :
    m9sc_06bbab_odBoxOk 4
      ⟨10933, 11445, 256, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od4_157 :
    m9sc_06bbab_odBoxOk 4
      ⟨22890, 23733, 512, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od4_158 :
    m9sc_06bbab_odBoxOk 4
      ⟨23733, 24576, 512, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od4_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9sc_06bbab_pPos m9sc_06bbab_pNeg m9sc_06bbab_pPosCol m9sc_06bbab_pNegCol
      4135 4136 11016 11018 8000 4
      48 1
      1909 256 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9sc_06bbab_pPos m9sc_06bbab_pNeg m9sc_06bbab_pPosCol m9sc_06bbab_pNegCol
      4135 4136 11016 11018 8000 4
      48 1
      5 1 (m9sc_06bbab_od4_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od4_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od4_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od4_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od4_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od4_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od4_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od4_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od4_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od4_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od4_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od4_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od4_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od4_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od4_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od4_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od4_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od4_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od4_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od4_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od4_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od4_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od4_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od4_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od4_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od4_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od4_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od4_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od4_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od4_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od4_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od4_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od4_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od4_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od4_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od4_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od4_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od4_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od4_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od4_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od4_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od4_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od4_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od4_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od4_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od4_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od4_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od4_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od4_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od4_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od4_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od4_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od4_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od4_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od4_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od4_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od4_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od4_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od4_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od4_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od4_59 <|
  hr
private theorem m9sc_06bbab_od4_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9sc_06bbab_pPos m9sc_06bbab_pNeg m9sc_06bbab_pPosCol m9sc_06bbab_pNegCol
      4135 4136 11016 11018 8000 4
      48 1
      3701 256 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9sc_06bbab_pPos m9sc_06bbab_pNeg m9sc_06bbab_pPosCol m9sc_06bbab_pNegCol
      4135 4136 11016 11018 8000 4
      48 1
      1909 256 (m9sc_06bbab_od4_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od4_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od4_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od4_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od4_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od4_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od4_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od4_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od4_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od4_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od4_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od4_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od4_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od4_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od4_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od4_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od4_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od4_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od4_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od4_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od4_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od4_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od4_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od4_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od4_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od4_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od4_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od4_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od4_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od4_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od4_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od4_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od4_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od4_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od4_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od4_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od4_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od4_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od4_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od4_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od4_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od4_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od4_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od4_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od4_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od4_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od4_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od4_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od4_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od4_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od4_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od4_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od4_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od4_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od4_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od4_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od4_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od4_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od4_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od4_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od4_119 <|
  hr
private theorem m9sc_06bbab_od4_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9sc_06bbab_pPos m9sc_06bbab_pNeg m9sc_06bbab_pPosCol m9sc_06bbab_pNegCol
      4135 4136 11016 11018 8000 4
      48 1
      3701 256 m9sc_06bbab_od4_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od4_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od4_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od4_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od4_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od4_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od4_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od4_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od4_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od4_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od4_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od4_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od4_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od4_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od4_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od4_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od4_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od4_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od4_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od4_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od4_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od4_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od4_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od4_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od4_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od4_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od4_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od4_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od4_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od4_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od4_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od4_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od4_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od4_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od4_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od4_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od4_155 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od4_156 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od4_157 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od4_158 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m9sc_06bbab_od4_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9sc_06bbab_pPos m9sc_06bbab_pNeg m9sc_06bbab_pPosCol m9sc_06bbab_pNegCol
      4135 4136 11016 11018 8000 4
      48 1
      5 1 m9sc_06bbab_od4_boxes = true :=
  m9sc_06bbab_od4_ok_s0 <|
  m9sc_06bbab_od4_ok_s1 <|
  m9sc_06bbab_od4_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
