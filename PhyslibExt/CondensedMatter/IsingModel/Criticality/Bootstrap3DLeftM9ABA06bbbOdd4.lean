/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9ABA06bbbCore

/-!
# Mixed Odd Chunk 4 for `[0.51675,0.517]x[1.376406,1.377188]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [4..4]` for `m9aba_06bbb` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9aba_06bbb_od4_0 :
    m9aba_06bbb_odBoxOk 4
      ⟨80, 81, 16, 43, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9aba_06bbb_od4_1 :
    m9aba_06bbb_odBoxOk 4
      ⟨81, 82, 16, 43, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9aba_06bbb_od4_2 :
    m9aba_06bbb_odBoxOk 4
      ⟨82, 83, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9aba_06bbb_od4_3 :
    m9aba_06bbb_odBoxOk 4
      ⟨83, 84, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9aba_06bbb_od4_4 :
    m9aba_06bbb_odBoxOk 4
      ⟨84, 85, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9aba_06bbb_od4_5 :
    m9aba_06bbb_odBoxOk 4
      ⟨85, 86, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9aba_06bbb_od4_6 :
    m9aba_06bbb_odBoxOk 4
      ⟨86, 87, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9aba_06bbb_od4_7 :
    m9aba_06bbb_odBoxOk 4
      ⟨87, 88, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9aba_06bbb_od4_8 :
    m9aba_06bbb_odBoxOk 4
      ⟨88, 89, 16, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bbb_od4_9 :
    m9aba_06bbb_odBoxOk 4
      ⟨89, 90, 16, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bbb_od4_10 :
    m9aba_06bbb_odBoxOk 4
      ⟨90, 91, 16, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bbb_od4_11 :
    m9aba_06bbb_odBoxOk 4
      ⟨91, 92, 16, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bbb_od4_12 :
    m9aba_06bbb_odBoxOk 4
      ⟨184, 185, 32, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bbb_od4_13 :
    m9aba_06bbb_odBoxOk 4
      ⟨185, 186, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bbb_od4_14 :
    m9aba_06bbb_odBoxOk 4
      ⟨186, 187, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bbb_od4_15 :
    m9aba_06bbb_odBoxOk 4
      ⟨187, 188, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bbb_od4_16 :
    m9aba_06bbb_odBoxOk 4
      ⟨188, 189, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bbb_od4_17 :
    m9aba_06bbb_odBoxOk 4
      ⟨189, 190, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bbb_od4_18 :
    m9aba_06bbb_odBoxOk 4
      ⟨190, 191, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bbb_od4_19 :
    m9aba_06bbb_odBoxOk 4
      ⟨191, 192, 32, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bbb_od4_20 :
    m9aba_06bbb_odBoxOk 4
      ⟨384, 385, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bbb_od4_21 :
    m9aba_06bbb_odBoxOk 4
      ⟨385, 386, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bbb_od4_22 :
    m9aba_06bbb_odBoxOk 4
      ⟨386, 387, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bbb_od4_23 :
    m9aba_06bbb_odBoxOk 4
      ⟨387, 388, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bbb_od4_24 :
    m9aba_06bbb_odBoxOk 4
      ⟨776, 777, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bbb_od4_25 :
    m9aba_06bbb_odBoxOk 4
      ⟨777, 778, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bbb_od4_26 :
    m9aba_06bbb_odBoxOk 4
      ⟨778, 779, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bbb_od4_27 :
    m9aba_06bbb_odBoxOk 4
      ⟨779, 780, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bbb_od4_28 :
    m9aba_06bbb_odBoxOk 4
      ⟨1560, 1561, 256, 48, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bbb_od4_29 :
    m9aba_06bbb_odBoxOk 4
      ⟨1561, 1562, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bbb_od4_30 :
    m9aba_06bbb_odBoxOk 4
      ⟨1562, 1563, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bbb_od4_31 :
    m9aba_06bbb_odBoxOk 4
      ⟨1563, 1564, 256, 48, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bbb_od4_32 :
    m9aba_06bbb_odBoxOk 4
      ⟨1564, 1565, 256, 48, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bbb_od4_33 :
    m9aba_06bbb_odBoxOk 4
      ⟨1565, 1566, 256, 48, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bbb_od4_34 :
    m9aba_06bbb_odBoxOk 4
      ⟨1566, 1567, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bbb_od4_35 :
    m9aba_06bbb_odBoxOk 4
      ⟨1567, 1569, 256, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bbb_od4_36 :
    m9aba_06bbb_odBoxOk 4
      ⟨1569, 1571, 256, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bbb_od4_37 :
    m9aba_06bbb_odBoxOk 4
      ⟨1571, 1573, 256, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bbb_od4_38 :
    m9aba_06bbb_odBoxOk 4
      ⟨1573, 1575, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bbb_od4_39 :
    m9aba_06bbb_odBoxOk 4
      ⟨1575, 1579, 256, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bbb_od4_40 :
    m9aba_06bbb_odBoxOk 4
      ⟨1579, 1583, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bbb_od4_41 :
    m9aba_06bbb_odBoxOk 4
      ⟨1583, 1587, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bbb_od4_42 :
    m9aba_06bbb_odBoxOk 4
      ⟨1587, 1591, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bbb_od4_43 :
    m9aba_06bbb_odBoxOk 4
      ⟨1591, 1599, 256, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bbb_od4_44 :
    m9aba_06bbb_odBoxOk 4
      ⟨1599, 1607, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bbb_od4_45 :
    m9aba_06bbb_odBoxOk 4
      ⟨1607, 1615, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bbb_od4_46 :
    m9aba_06bbb_odBoxOk 4
      ⟨1615, 1623, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bbb_od4_47 :
    m9aba_06bbb_odBoxOk 4
      ⟨1623, 1631, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bbb_od4_48 :
    m9aba_06bbb_odBoxOk 4
      ⟨1631, 1639, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bbb_od4_49 :
    m9aba_06bbb_odBoxOk 4
      ⟨1639, 1647, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bbb_od4_50 :
    m9aba_06bbb_odBoxOk 4
      ⟨1647, 1663, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bbb_od4_51 :
    m9aba_06bbb_odBoxOk 4
      ⟨1663, 1679, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bbb_od4_52 :
    m9aba_06bbb_odBoxOk 4
      ⟨1679, 1695, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bbb_od4_53 :
    m9aba_06bbb_odBoxOk 4
      ⟨1695, 1711, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bbb_od4_54 :
    m9aba_06bbb_odBoxOk 4
      ⟨1711, 1727, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bbb_od4_55 :
    m9aba_06bbb_odBoxOk 4
      ⟨1727, 1743, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bbb_od4_56 :
    m9aba_06bbb_odBoxOk 4
      ⟨1743, 1759, 256, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bbb_od4_57 :
    m9aba_06bbb_odBoxOk 4
      ⟨1759, 1775, 256, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bbb_od4_58 :
    m9aba_06bbb_odBoxOk 4
      ⟨1775, 1791, 256, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bbb_od4_59 :
    m9aba_06bbb_odBoxOk 4
      ⟨1791, 1807, 256, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bbb_od4_60 :
    m9aba_06bbb_odBoxOk 4
      ⟨1807, 1823, 256, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bbb_od4_61 :
    m9aba_06bbb_odBoxOk 4
      ⟨1823, 1839, 256, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bbb_od4_62 :
    m9aba_06bbb_odBoxOk 4
      ⟨1839, 1871, 256, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bbb_od4_63 :
    m9aba_06bbb_odBoxOk 4
      ⟨1871, 1903, 256, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bbb_od4_64 :
    m9aba_06bbb_odBoxOk 4
      ⟨1903, 1935, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bbb_od4_65 :
    m9aba_06bbb_odBoxOk 4
      ⟨1935, 1967, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bbb_od4_66 :
    m9aba_06bbb_odBoxOk 4
      ⟨1967, 1999, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bbb_od4_67 :
    m9aba_06bbb_odBoxOk 4
      ⟨1999, 2031, 256, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bbb_od4_68 :
    m9aba_06bbb_odBoxOk 4
      ⟨2031, 2063, 256, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bbb_od4_69 :
    m9aba_06bbb_odBoxOk 4
      ⟨2063, 2095, 256, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bbb_od4_70 :
    m9aba_06bbb_odBoxOk 4
      ⟨2095, 2127, 256, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bbb_od4_71 :
    m9aba_06bbb_odBoxOk 4
      ⟨2127, 2159, 256, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bbb_od4_72 :
    m9aba_06bbb_odBoxOk 4
      ⟨2159, 2191, 256, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bbb_od4_73 :
    m9aba_06bbb_odBoxOk 4
      ⟨2191, 2223, 256, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bbb_od4_74 :
    m9aba_06bbb_odBoxOk 4
      ⟨2223, 2255, 256, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bbb_od4_75 :
    m9aba_06bbb_odBoxOk 4
      ⟨2255, 2287, 256, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bbb_od4_76 :
    m9aba_06bbb_odBoxOk 4
      ⟨2287, 2319, 256, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bbb_od4_77 :
    m9aba_06bbb_odBoxOk 4
      ⟨2319, 2351, 256, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bbb_od4_78 :
    m9aba_06bbb_odBoxOk 4
      ⟨2351, 2383, 256, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bbb_od4_79 :
    m9aba_06bbb_odBoxOk 4
      ⟨2383, 2415, 256, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bbb_od4_80 :
    m9aba_06bbb_odBoxOk 4
      ⟨2415, 2447, 256, 39, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bbb_od4_81 :
    m9aba_06bbb_odBoxOk 4
      ⟨2447, 2463, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bbb_od4_82 :
    m9aba_06bbb_odBoxOk 4
      ⟨2463, 2479, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bbb_od4_83 :
    m9aba_06bbb_odBoxOk 4
      ⟨2479, 2495, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bbb_od4_84 :
    m9aba_06bbb_odBoxOk 4
      ⟨2495, 2511, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bbb_od4_85 :
    m9aba_06bbb_odBoxOk 4
      ⟨2511, 2527, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bbb_od4_86 :
    m9aba_06bbb_odBoxOk 4
      ⟨2527, 2543, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bbb_od4_87 :
    m9aba_06bbb_odBoxOk 4
      ⟨2543, 2559, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bbb_od4_88 :
    m9aba_06bbb_odBoxOk 4
      ⟨2559, 2575, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bbb_od4_89 :
    m9aba_06bbb_odBoxOk 4
      ⟨2575, 2591, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bbb_od4_90 :
    m9aba_06bbb_odBoxOk 4
      ⟨2591, 2607, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bbb_od4_91 :
    m9aba_06bbb_odBoxOk 4
      ⟨2607, 2623, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bbb_od4_92 :
    m9aba_06bbb_odBoxOk 4
      ⟨2623, 2639, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bbb_od4_93 :
    m9aba_06bbb_odBoxOk 4
      ⟨2639, 2655, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bbb_od4_94 :
    m9aba_06bbb_odBoxOk 4
      ⟨2655, 2671, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bbb_od4_95 :
    m9aba_06bbb_odBoxOk 4
      ⟨2671, 2687, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bbb_od4_96 :
    m9aba_06bbb_odBoxOk 4
      ⟨2687, 2703, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bbb_od4_97 :
    m9aba_06bbb_odBoxOk 4
      ⟨2703, 2719, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bbb_od4_98 :
    m9aba_06bbb_odBoxOk 4
      ⟨2719, 2735, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bbb_od4_99 :
    m9aba_06bbb_odBoxOk 4
      ⟨2735, 2751, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bbb_od4_100 :
    m9aba_06bbb_odBoxOk 4
      ⟨2751, 2767, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bbb_od4_101 :
    m9aba_06bbb_odBoxOk 4
      ⟨2767, 2783, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bbb_od4_102 :
    m9aba_06bbb_odBoxOk 4
      ⟨2783, 2799, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bbb_od4_103 :
    m9aba_06bbb_odBoxOk 4
      ⟨2799, 2815, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bbb_od4_104 :
    m9aba_06bbb_odBoxOk 4
      ⟨2815, 2831, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bbb_od4_105 :
    m9aba_06bbb_odBoxOk 4
      ⟨2831, 2847, 256, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bbb_od4_106 :
    m9aba_06bbb_odBoxOk 4
      ⟨2847, 2863, 256, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bbb_od4_107 :
    m9aba_06bbb_odBoxOk 4
      ⟨2863, 2879, 256, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bbb_od4_108 :
    m9aba_06bbb_odBoxOk 4
      ⟨2879, 2911, 256, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bbb_od4_109 :
    m9aba_06bbb_odBoxOk 4
      ⟨2911, 2943, 256, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bbb_od4_110 :
    m9aba_06bbb_odBoxOk 4
      ⟨2943, 2975, 256, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bbb_od4_111 :
    m9aba_06bbb_odBoxOk 4
      ⟨2975, 3007, 256, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bbb_od4_112 :
    m9aba_06bbb_odBoxOk 4
      ⟨3007, 3039, 256, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bbb_od4_113 :
    m9aba_06bbb_odBoxOk 4
      ⟨3039, 3071, 256, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bbb_od4_114 :
    m9aba_06bbb_odBoxOk 4
      ⟨3071, 3103, 256, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bbb_od4_115 :
    m9aba_06bbb_odBoxOk 4
      ⟨3103, 3135, 256, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bbb_od4_116 :
    m9aba_06bbb_odBoxOk 4
      ⟨3135, 3167, 256, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bbb_od4_117 :
    m9aba_06bbb_odBoxOk 4
      ⟨3167, 3199, 256, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bbb_od4_118 :
    m9aba_06bbb_odBoxOk 4
      ⟨3199, 3231, 256, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bbb_od4_119 :
    m9aba_06bbb_odBoxOk 4
      ⟨3231, 3263, 256, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bbb_od4_120 :
    m9aba_06bbb_odBoxOk 4
      ⟨3263, 3295, 256, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bbb_od4_121 :
    m9aba_06bbb_odBoxOk 4
      ⟨3295, 3327, 256, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bbb_od4_122 :
    m9aba_06bbb_odBoxOk 4
      ⟨3327, 3391, 256, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bbb_od4_123 :
    m9aba_06bbb_odBoxOk 4
      ⟨3391, 3455, 256, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bbb_od4_124 :
    m9aba_06bbb_odBoxOk 4
      ⟨3455, 3519, 256, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bbb_od4_125 :
    m9aba_06bbb_odBoxOk 4
      ⟨3519, 3583, 256, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bbb_od4_126 :
    m9aba_06bbb_odBoxOk 4
      ⟨3583, 3647, 256, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bbb_od4_127 :
    m9aba_06bbb_odBoxOk 4
      ⟨3647, 3711, 256, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bbb_od4_128 :
    m9aba_06bbb_odBoxOk 4
      ⟨3711, 3775, 256, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bbb_od4_129 :
    m9aba_06bbb_odBoxOk 4
      ⟨3775, 3839, 256, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bbb_od4_130 :
    m9aba_06bbb_odBoxOk 4
      ⟨3839, 3903, 256, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bbb_od4_131 :
    m9aba_06bbb_odBoxOk 4
      ⟨3903, 3967, 256, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bbb_od4_132 :
    m9aba_06bbb_odBoxOk 4
      ⟨3967, 4031, 256, 33, 10, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bbb_od4_133 :
    m9aba_06bbb_odBoxOk 4
      ⟨4031, 4095, 256, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bbb_od4_134 :
    m9aba_06bbb_odBoxOk 4
      ⟨4095, 4159, 256, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bbb_od4_135 :
    m9aba_06bbb_odBoxOk 4
      ⟨4159, 4223, 256, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bbb_od4_136 :
    m9aba_06bbb_odBoxOk 4
      ⟨4223, 4287, 256, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bbb_od4_137 :
    m9aba_06bbb_odBoxOk 4
      ⟨4287, 4415, 256, 32, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bbb_od4_138 :
    m9aba_06bbb_odBoxOk 4
      ⟨4415, 4543, 256, 31, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bbb_od4_139 :
    m9aba_06bbb_odBoxOk 4
      ⟨4543, 4671, 256, 31, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bbb_od4_140 :
    m9aba_06bbb_odBoxOk 4
      ⟨4671, 4799, 256, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bbb_od4_141 :
    m9aba_06bbb_odBoxOk 4
      ⟨4799, 4927, 256, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bbb_od4_142 :
    m9aba_06bbb_odBoxOk 4
      ⟨4927, 5055, 256, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bbb_od4_143 :
    m9aba_06bbb_odBoxOk 4
      ⟨5055, 5183, 256, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bbb_od4_144 :
    m9aba_06bbb_odBoxOk 4
      ⟨5183, 5311, 256, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bbb_od4_145 :
    m9aba_06bbb_odBoxOk 4
      ⟨5311, 5439, 256, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bbb_od4_146 :
    m9aba_06bbb_odBoxOk 4
      ⟨5439, 5567, 256, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bbb_od4_147 :
    m9aba_06bbb_odBoxOk 4
      ⟨5567, 5695, 256, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bbb_od4_148 :
    m9aba_06bbb_odBoxOk 4
      ⟨5695, 5823, 256, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bbb_od4_149 :
    m9aba_06bbb_odBoxOk 4
      ⟨5823, 5951, 256, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bbb_od4_150 :
    m9aba_06bbb_odBoxOk 4
      ⟨5951, 6079, 256, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bbb_od4_151 :
    m9aba_06bbb_odBoxOk 4
      ⟨6079, 6207, 256, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bbb_od4_152 :
    m9aba_06bbb_odBoxOk 4
      ⟨6207, 6335, 256, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bbb_od4_153 :
    m9aba_06bbb_odBoxOk 4
      ⟨6335, 6591, 256, 24, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bbb_od4_154 :
    m9aba_06bbb_odBoxOk 4
      ⟨6591, 6847, 256, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bbb_od4_155 :
    m9aba_06bbb_odBoxOk 4
      ⟨6847, 7103, 256, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bbb_od4_156 :
    m9aba_06bbb_odBoxOk 4
      ⟨7103, 7359, 256, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bbb_od4_157 :
    m9aba_06bbb_odBoxOk 4
      ⟨7359, 7615, 256, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bbb_od4_158 :
    m9aba_06bbb_odBoxOk 4
      ⟨7615, 7871, 256, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bbb_od4_159 :
    m9aba_06bbb_odBoxOk 4
      ⟨7871, 8127, 256, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bbb_od4_160 :
    m9aba_06bbb_odBoxOk 4
      ⟨8127, 8383, 256, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bbb_od4_161 :
    m9aba_06bbb_odBoxOk 4
      ⟨8383, 8639, 256, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bbb_od4_162 :
    m9aba_06bbb_odBoxOk 4
      ⟨8639, 8895, 256, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bbb_od4_163 :
    m9aba_06bbb_odBoxOk 4
      ⟨8895, 9151, 256, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bbb_od4_164 :
    m9aba_06bbb_odBoxOk 4
      ⟨9151, 9407, 256, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bbb_od4_165 :
    m9aba_06bbb_odBoxOk 4
      ⟨9407, 9663, 256, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bbb_od4_166 :
    m9aba_06bbb_odBoxOk 4
      ⟨9663, 9919, 256, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bbb_od4_167 :
    m9aba_06bbb_odBoxOk 4
      ⟨9919, 10175, 256, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bbb_od4_168 :
    m9aba_06bbb_odBoxOk 4
      ⟨10175, 10431, 256, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bbb_od4_169 :
    m9aba_06bbb_odBoxOk 4
      ⟨10431, 10943, 256, 8, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bbb_od4_170 :
    m9aba_06bbb_odBoxOk 4
      ⟨10943, 11455, 256, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bbb_od4_171 :
    m9aba_06bbb_odBoxOk 4
      ⟨22910, 23743, 512, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bbb_od4_172 :
    m9aba_06bbb_odBoxOk 4
      ⟨23743, 24576, 512, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bbb_od4_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9aba_06bbb_pPos m9aba_06bbb_pNeg m9aba_06bbb_pPosCol m9aba_06bbb_pNegCol
      16536 16544 44045 44070 32000 4
      48 1
      1807 256 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9aba_06bbb_pPos m9aba_06bbb_pNeg m9aba_06bbb_pPosCol m9aba_06bbb_pNegCol
      16536 16544 44045 44070 32000 4
      48 1
      5 1 (m9aba_06bbb_od4_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bbb_od4_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bbb_od4_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bbb_od4_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bbb_od4_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bbb_od4_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bbb_od4_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bbb_od4_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bbb_od4_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bbb_od4_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bbb_od4_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bbb_od4_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bbb_od4_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bbb_od4_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bbb_od4_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bbb_od4_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bbb_od4_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bbb_od4_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bbb_od4_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bbb_od4_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bbb_od4_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bbb_od4_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bbb_od4_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bbb_od4_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bbb_od4_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bbb_od4_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bbb_od4_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bbb_od4_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bbb_od4_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bbb_od4_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bbb_od4_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bbb_od4_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bbb_od4_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bbb_od4_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bbb_od4_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bbb_od4_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bbb_od4_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bbb_od4_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bbb_od4_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bbb_od4_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bbb_od4_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bbb_od4_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bbb_od4_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bbb_od4_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bbb_od4_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bbb_od4_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bbb_od4_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bbb_od4_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bbb_od4_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bbb_od4_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bbb_od4_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bbb_od4_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bbb_od4_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bbb_od4_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bbb_od4_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bbb_od4_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bbb_od4_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bbb_od4_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bbb_od4_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bbb_od4_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bbb_od4_59 <|
  hr
private theorem m9aba_06bbb_od4_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9aba_06bbb_pPos m9aba_06bbb_pNeg m9aba_06bbb_pPosCol m9aba_06bbb_pNegCol
      16536 16544 44045 44070 32000 4
      48 1
      3263 256 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9aba_06bbb_pPos m9aba_06bbb_pNeg m9aba_06bbb_pPosCol m9aba_06bbb_pNegCol
      16536 16544 44045 44070 32000 4
      48 1
      1807 256 (m9aba_06bbb_od4_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bbb_od4_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bbb_od4_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bbb_od4_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bbb_od4_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bbb_od4_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bbb_od4_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bbb_od4_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bbb_od4_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bbb_od4_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bbb_od4_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bbb_od4_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bbb_od4_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bbb_od4_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bbb_od4_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bbb_od4_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bbb_od4_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bbb_od4_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bbb_od4_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bbb_od4_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bbb_od4_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bbb_od4_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bbb_od4_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bbb_od4_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bbb_od4_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bbb_od4_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bbb_od4_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bbb_od4_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bbb_od4_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bbb_od4_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bbb_od4_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bbb_od4_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bbb_od4_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bbb_od4_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bbb_od4_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bbb_od4_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bbb_od4_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bbb_od4_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bbb_od4_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bbb_od4_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bbb_od4_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bbb_od4_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bbb_od4_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bbb_od4_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bbb_od4_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bbb_od4_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bbb_od4_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bbb_od4_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bbb_od4_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bbb_od4_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bbb_od4_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bbb_od4_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bbb_od4_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bbb_od4_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bbb_od4_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bbb_od4_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bbb_od4_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bbb_od4_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bbb_od4_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bbb_od4_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bbb_od4_119 <|
  hr
private theorem m9aba_06bbb_od4_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9aba_06bbb_pPos m9aba_06bbb_pNeg m9aba_06bbb_pPosCol m9aba_06bbb_pNegCol
      16536 16544 44045 44070 32000 4
      48 1
      3263 256 m9aba_06bbb_od4_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bbb_od4_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bbb_od4_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bbb_od4_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bbb_od4_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bbb_od4_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bbb_od4_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bbb_od4_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bbb_od4_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bbb_od4_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bbb_od4_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bbb_od4_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bbb_od4_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bbb_od4_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bbb_od4_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bbb_od4_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bbb_od4_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bbb_od4_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bbb_od4_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bbb_od4_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bbb_od4_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bbb_od4_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bbb_od4_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bbb_od4_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bbb_od4_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bbb_od4_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bbb_od4_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bbb_od4_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bbb_od4_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bbb_od4_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bbb_od4_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bbb_od4_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bbb_od4_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bbb_od4_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bbb_od4_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bbb_od4_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bbb_od4_155 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bbb_od4_156 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bbb_od4_157 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bbb_od4_158 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bbb_od4_159 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bbb_od4_160 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bbb_od4_161 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bbb_od4_162 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bbb_od4_163 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bbb_od4_164 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bbb_od4_165 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bbb_od4_166 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bbb_od4_167 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bbb_od4_168 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bbb_od4_169 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bbb_od4_170 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bbb_od4_171 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bbb_od4_172 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m9aba_06bbb_od4_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9aba_06bbb_pPos m9aba_06bbb_pNeg m9aba_06bbb_pPosCol m9aba_06bbb_pNegCol
      16536 16544 44045 44070 32000 4
      48 1
      5 1 m9aba_06bbb_od4_boxes = true :=
  m9aba_06bbb_od4_ok_s0 <|
  m9aba_06bbb_od4_ok_s1 <|
  m9aba_06bbb_od4_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
