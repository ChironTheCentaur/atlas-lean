/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T06U01bbbbaCore

/-!
# Mixed Odd Chunk 4 for `[0.516875,0.517]x[1.39625,1.396375]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [4..4]` for `m9t06u_01bbbba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9t06u_01bbbba_od4_0 :
    m9t06u_01bbbba_odBoxOk 4
      ⟨160, 161, 32, 43, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od4_1 :
    m9t06u_01bbbba_odBoxOk 4
      ⟨161, 163, 32, 43, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od4_2 :
    m9t06u_01bbbba_odBoxOk 4
      ⟨163, 165, 32, 43, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od4_3 :
    m9t06u_01bbbba_odBoxOk 4
      ⟨165, 167, 32, 43, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od4_4 :
    m9t06u_01bbbba_odBoxOk 4
      ⟨167, 169, 32, 43, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od4_5 :
    m9t06u_01bbbba_odBoxOk 4
      ⟨169, 171, 32, 43, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od4_6 :
    m9t06u_01bbbba_odBoxOk 4
      ⟨171, 173, 32, 43, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od4_7 :
    m9t06u_01bbbba_odBoxOk 4
      ⟨173, 175, 32, 43, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od4_8 :
    m9t06u_01bbbba_odBoxOk 4
      ⟨175, 177, 32, 43, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od4_9 :
    m9t06u_01bbbba_odBoxOk 4
      ⟨177, 179, 32, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od4_10 :
    m9t06u_01bbbba_odBoxOk 4
      ⟨179, 181, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od4_11 :
    m9t06u_01bbbba_odBoxOk 4
      ⟨181, 183, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od4_12 :
    m9t06u_01bbbba_odBoxOk 4
      ⟨183, 184, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od4_13 :
    m9t06u_01bbbba_odBoxOk 4
      ⟨184, 185, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od4_14 :
    m9t06u_01bbbba_odBoxOk 4
      ⟨185, 186, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od4_15 :
    m9t06u_01bbbba_odBoxOk 4
      ⟨186, 187, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od4_16 :
    m9t06u_01bbbba_odBoxOk 4
      ⟨187, 188, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od4_17 :
    m9t06u_01bbbba_odBoxOk 4
      ⟨188, 189, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od4_18 :
    m9t06u_01bbbba_odBoxOk 4
      ⟨189, 190, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od4_19 :
    m9t06u_01bbbba_odBoxOk 4
      ⟨190, 191, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od4_20 :
    m9t06u_01bbbba_odBoxOk 4
      ⟨191, 192, 32, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od4_21 :
    m9t06u_01bbbba_odBoxOk 4
      ⟨384, 385, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od4_22 :
    m9t06u_01bbbba_odBoxOk 4
      ⟨385, 386, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od4_23 :
    m9t06u_01bbbba_odBoxOk 4
      ⟨386, 387, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od4_24 :
    m9t06u_01bbbba_odBoxOk 4
      ⟨387, 388, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od4_25 :
    m9t06u_01bbbba_odBoxOk 4
      ⟨388, 389, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od4_26 :
    m9t06u_01bbbba_odBoxOk 4
      ⟨778, 779, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od4_27 :
    m9t06u_01bbbba_odBoxOk 4
      ⟨779, 780, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od4_28 :
    m9t06u_01bbbba_odBoxOk 4
      ⟨780, 781, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od4_29 :
    m9t06u_01bbbba_odBoxOk 4
      ⟨781, 782, 128, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od4_30 :
    m9t06u_01bbbba_odBoxOk 4
      ⟨1564, 1565, 256, 48, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od4_31 :
    m9t06u_01bbbba_odBoxOk 4
      ⟨1565, 1566, 256, 48, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od4_32 :
    m9t06u_01bbbba_odBoxOk 4
      ⟨1566, 1567, 256, 48, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od4_33 :
    m9t06u_01bbbba_odBoxOk 4
      ⟨1567, 1568, 256, 48, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od4_34 :
    m9t06u_01bbbba_odBoxOk 4
      ⟨1568, 1569, 256, 48, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od4_35 :
    m9t06u_01bbbba_odBoxOk 4
      ⟨1569, 1571, 256, 42, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od4_36 :
    m9t06u_01bbbba_odBoxOk 4
      ⟨1571, 1573, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od4_37 :
    m9t06u_01bbbba_odBoxOk 4
      ⟨1573, 1575, 256, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od4_38 :
    m9t06u_01bbbba_odBoxOk 4
      ⟨1575, 1579, 256, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od4_39 :
    m9t06u_01bbbba_odBoxOk 4
      ⟨1579, 1583, 256, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od4_40 :
    m9t06u_01bbbba_odBoxOk 4
      ⟨1583, 1587, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od4_41 :
    m9t06u_01bbbba_odBoxOk 4
      ⟨1587, 1591, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od4_42 :
    m9t06u_01bbbba_odBoxOk 4
      ⟨1591, 1599, 256, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od4_43 :
    m9t06u_01bbbba_odBoxOk 4
      ⟨1599, 1607, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od4_44 :
    m9t06u_01bbbba_odBoxOk 4
      ⟨1607, 1615, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od4_45 :
    m9t06u_01bbbba_odBoxOk 4
      ⟨1615, 1623, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od4_46 :
    m9t06u_01bbbba_odBoxOk 4
      ⟨1623, 1631, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od4_47 :
    m9t06u_01bbbba_odBoxOk 4
      ⟨1631, 1647, 256, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od4_48 :
    m9t06u_01bbbba_odBoxOk 4
      ⟨1647, 1663, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od4_49 :
    m9t06u_01bbbba_odBoxOk 4
      ⟨1663, 1679, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od4_50 :
    m9t06u_01bbbba_odBoxOk 4
      ⟨1679, 1695, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od4_51 :
    m9t06u_01bbbba_odBoxOk 4
      ⟨1695, 1711, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od4_52 :
    m9t06u_01bbbba_odBoxOk 4
      ⟨1711, 1727, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od4_53 :
    m9t06u_01bbbba_odBoxOk 4
      ⟨1727, 1743, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od4_54 :
    m9t06u_01bbbba_odBoxOk 4
      ⟨1743, 1759, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od4_55 :
    m9t06u_01bbbba_odBoxOk 4
      ⟨1759, 1791, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od4_56 :
    m9t06u_01bbbba_odBoxOk 4
      ⟨1791, 1823, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od4_57 :
    m9t06u_01bbbba_odBoxOk 4
      ⟨1823, 1855, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od4_58 :
    m9t06u_01bbbba_odBoxOk 4
      ⟨1855, 1887, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od4_59 :
    m9t06u_01bbbba_odBoxOk 4
      ⟨1887, 1919, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od4_60 :
    m9t06u_01bbbba_odBoxOk 4
      ⟨1919, 1951, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od4_61 :
    m9t06u_01bbbba_odBoxOk 4
      ⟨1951, 1983, 256, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od4_62 :
    m9t06u_01bbbba_odBoxOk 4
      ⟨1983, 2015, 256, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od4_63 :
    m9t06u_01bbbba_odBoxOk 4
      ⟨2015, 2047, 256, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od4_64 :
    m9t06u_01bbbba_odBoxOk 4
      ⟨2047, 2079, 256, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od4_65 :
    m9t06u_01bbbba_odBoxOk 4
      ⟨2079, 2111, 256, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od4_66 :
    m9t06u_01bbbba_odBoxOk 4
      ⟨2111, 2143, 256, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od4_67 :
    m9t06u_01bbbba_odBoxOk 4
      ⟨2143, 2175, 256, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od4_68 :
    m9t06u_01bbbba_odBoxOk 4
      ⟨2175, 2207, 256, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od4_69 :
    m9t06u_01bbbba_odBoxOk 4
      ⟨2207, 2239, 256, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od4_70 :
    m9t06u_01bbbba_odBoxOk 4
      ⟨2239, 2271, 256, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od4_71 :
    m9t06u_01bbbba_odBoxOk 4
      ⟨2271, 2303, 256, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od4_72 :
    m9t06u_01bbbba_odBoxOk 4
      ⟨2303, 2335, 256, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od4_73 :
    m9t06u_01bbbba_odBoxOk 4
      ⟨2335, 2367, 256, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od4_74 :
    m9t06u_01bbbba_odBoxOk 4
      ⟨2367, 2399, 256, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od4_75 :
    m9t06u_01bbbba_odBoxOk 4
      ⟨2399, 2431, 256, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od4_76 :
    m9t06u_01bbbba_odBoxOk 4
      ⟨2431, 2463, 256, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od4_77 :
    m9t06u_01bbbba_odBoxOk 4
      ⟨2463, 2479, 256, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od4_78 :
    m9t06u_01bbbba_odBoxOk 4
      ⟨2479, 2495, 256, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od4_79 :
    m9t06u_01bbbba_odBoxOk 4
      ⟨2495, 2511, 256, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od4_80 :
    m9t06u_01bbbba_odBoxOk 4
      ⟨2511, 2527, 256, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od4_81 :
    m9t06u_01bbbba_odBoxOk 4
      ⟨2527, 2543, 256, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od4_82 :
    m9t06u_01bbbba_odBoxOk 4
      ⟨2543, 2559, 256, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od4_83 :
    m9t06u_01bbbba_odBoxOk 4
      ⟨2559, 2575, 256, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od4_84 :
    m9t06u_01bbbba_odBoxOk 4
      ⟨2575, 2591, 256, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od4_85 :
    m9t06u_01bbbba_odBoxOk 4
      ⟨2591, 2607, 256, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od4_86 :
    m9t06u_01bbbba_odBoxOk 4
      ⟨2607, 2623, 256, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od4_87 :
    m9t06u_01bbbba_odBoxOk 4
      ⟨2623, 2631, 256, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od4_88 :
    m9t06u_01bbbba_odBoxOk 4
      ⟨2631, 2639, 256, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od4_89 :
    m9t06u_01bbbba_odBoxOk 4
      ⟨2639, 2647, 256, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od4_90 :
    m9t06u_01bbbba_odBoxOk 4
      ⟨2647, 2655, 256, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od4_91 :
    m9t06u_01bbbba_odBoxOk 4
      ⟨2655, 2663, 256, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od4_92 :
    m9t06u_01bbbba_odBoxOk 4
      ⟨2663, 2671, 256, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od4_93 :
    m9t06u_01bbbba_odBoxOk 4
      ⟨2671, 2679, 256, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od4_94 :
    m9t06u_01bbbba_odBoxOk 4
      ⟨2679, 2687, 256, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od4_95 :
    m9t06u_01bbbba_odBoxOk 4
      ⟨2687, 2695, 256, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od4_96 :
    m9t06u_01bbbba_odBoxOk 4
      ⟨2695, 2703, 256, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od4_97 :
    m9t06u_01bbbba_odBoxOk 4
      ⟨2703, 2711, 256, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od4_98 :
    m9t06u_01bbbba_odBoxOk 4
      ⟨2711, 2719, 256, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od4_99 :
    m9t06u_01bbbba_odBoxOk 4
      ⟨2719, 2727, 256, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od4_100 :
    m9t06u_01bbbba_odBoxOk 4
      ⟨2727, 2735, 256, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od4_101 :
    m9t06u_01bbbba_odBoxOk 4
      ⟨2735, 2743, 256, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od4_102 :
    m9t06u_01bbbba_odBoxOk 4
      ⟨2743, 2751, 256, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od4_103 :
    m9t06u_01bbbba_odBoxOk 4
      ⟨2751, 2759, 256, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od4_104 :
    m9t06u_01bbbba_odBoxOk 4
      ⟨2759, 2775, 256, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od4_105 :
    m9t06u_01bbbba_odBoxOk 4
      ⟨2775, 2791, 256, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od4_106 :
    m9t06u_01bbbba_odBoxOk 4
      ⟨2791, 2807, 256, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od4_107 :
    m9t06u_01bbbba_odBoxOk 4
      ⟨2807, 2823, 256, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od4_108 :
    m9t06u_01bbbba_odBoxOk 4
      ⟨2823, 2839, 256, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od4_109 :
    m9t06u_01bbbba_odBoxOk 4
      ⟨2839, 2855, 256, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od4_110 :
    m9t06u_01bbbba_odBoxOk 4
      ⟨2855, 2871, 256, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od4_111 :
    m9t06u_01bbbba_odBoxOk 4
      ⟨2871, 2887, 256, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od4_112 :
    m9t06u_01bbbba_odBoxOk 4
      ⟨2887, 2919, 256, 37, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od4_113 :
    m9t06u_01bbbba_odBoxOk 4
      ⟨2919, 2951, 256, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od4_114 :
    m9t06u_01bbbba_odBoxOk 4
      ⟨2951, 2983, 256, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od4_115 :
    m9t06u_01bbbba_odBoxOk 4
      ⟨2983, 3015, 256, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od4_116 :
    m9t06u_01bbbba_odBoxOk 4
      ⟨3015, 3047, 256, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od4_117 :
    m9t06u_01bbbba_odBoxOk 4
      ⟨3047, 3079, 256, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od4_118 :
    m9t06u_01bbbba_odBoxOk 4
      ⟨3079, 3111, 256, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od4_119 :
    m9t06u_01bbbba_odBoxOk 4
      ⟨3111, 3143, 256, 36, 9, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od4_120 :
    m9t06u_01bbbba_odBoxOk 4
      ⟨3143, 3175, 256, 36, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od4_121 :
    m9t06u_01bbbba_odBoxOk 4
      ⟨3175, 3207, 256, 36, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od4_122 :
    m9t06u_01bbbba_odBoxOk 4
      ⟨3207, 3271, 256, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od4_123 :
    m9t06u_01bbbba_odBoxOk 4
      ⟨3271, 3335, 256, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od4_124 :
    m9t06u_01bbbba_odBoxOk 4
      ⟨3335, 3399, 256, 35, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od4_125 :
    m9t06u_01bbbba_odBoxOk 4
      ⟨3399, 3463, 256, 35, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od4_126 :
    m9t06u_01bbbba_odBoxOk 4
      ⟨3463, 3527, 256, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od4_127 :
    m9t06u_01bbbba_odBoxOk 4
      ⟨3527, 3591, 256, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od4_128 :
    m9t06u_01bbbba_odBoxOk 4
      ⟨3591, 3655, 256, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od4_129 :
    m9t06u_01bbbba_odBoxOk 4
      ⟨3655, 3719, 256, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od4_130 :
    m9t06u_01bbbba_odBoxOk 4
      ⟨3719, 3783, 256, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od4_131 :
    m9t06u_01bbbba_odBoxOk 4
      ⟨3783, 3847, 256, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od4_132 :
    m9t06u_01bbbba_odBoxOk 4
      ⟨3847, 3911, 256, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od4_133 :
    m9t06u_01bbbba_odBoxOk 4
      ⟨3911, 3975, 256, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od4_134 :
    m9t06u_01bbbba_odBoxOk 4
      ⟨3975, 4103, 256, 33, 9, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od4_135 :
    m9t06u_01bbbba_odBoxOk 4
      ⟨4103, 4231, 256, 32, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od4_136 :
    m9t06u_01bbbba_odBoxOk 4
      ⟨4231, 4359, 256, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od4_137 :
    m9t06u_01bbbba_odBoxOk 4
      ⟨4359, 4487, 256, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od4_138 :
    m9t06u_01bbbba_odBoxOk 4
      ⟨4487, 4615, 256, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od4_139 :
    m9t06u_01bbbba_odBoxOk 4
      ⟨4615, 4743, 256, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od4_140 :
    m9t06u_01bbbba_odBoxOk 4
      ⟨4743, 4871, 256, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od4_141 :
    m9t06u_01bbbba_odBoxOk 4
      ⟨4871, 4999, 256, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od4_142 :
    m9t06u_01bbbba_odBoxOk 4
      ⟨4999, 5127, 256, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od4_143 :
    m9t06u_01bbbba_odBoxOk 4
      ⟨5127, 5255, 256, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od4_144 :
    m9t06u_01bbbba_odBoxOk 4
      ⟨5255, 5383, 256, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od4_145 :
    m9t06u_01bbbba_odBoxOk 4
      ⟨5383, 5511, 256, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od4_146 :
    m9t06u_01bbbba_odBoxOk 4
      ⟨5511, 5639, 256, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od4_147 :
    m9t06u_01bbbba_odBoxOk 4
      ⟨5639, 5767, 256, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od4_148 :
    m9t06u_01bbbba_odBoxOk 4
      ⟨5767, 5895, 256, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od4_149 :
    m9t06u_01bbbba_odBoxOk 4
      ⟨5895, 6151, 256, 25, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od4_150 :
    m9t06u_01bbbba_odBoxOk 4
      ⟨6151, 6407, 256, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od4_151 :
    m9t06u_01bbbba_odBoxOk 4
      ⟨6407, 6663, 256, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od4_152 :
    m9t06u_01bbbba_odBoxOk 4
      ⟨6663, 6919, 256, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od4_153 :
    m9t06u_01bbbba_odBoxOk 4
      ⟨6919, 7175, 256, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od4_154 :
    m9t06u_01bbbba_odBoxOk 4
      ⟨7175, 7431, 256, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od4_155 :
    m9t06u_01bbbba_odBoxOk 4
      ⟨7431, 7687, 256, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od4_156 :
    m9t06u_01bbbba_odBoxOk 4
      ⟨7687, 7943, 256, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od4_157 :
    m9t06u_01bbbba_odBoxOk 4
      ⟨7943, 8199, 256, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od4_158 :
    m9t06u_01bbbba_odBoxOk 4
      ⟨8199, 8455, 256, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od4_159 :
    m9t06u_01bbbba_odBoxOk 4
      ⟨8455, 8711, 256, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od4_160 :
    m9t06u_01bbbba_odBoxOk 4
      ⟨8711, 8967, 256, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od4_161 :
    m9t06u_01bbbba_odBoxOk 4
      ⟨8967, 9223, 256, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od4_162 :
    m9t06u_01bbbba_odBoxOk 4
      ⟨9223, 9479, 256, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od4_163 :
    m9t06u_01bbbba_odBoxOk 4
      ⟨9479, 9735, 256, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od4_164 :
    m9t06u_01bbbba_odBoxOk 4
      ⟨9735, 9991, 256, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od4_165 :
    m9t06u_01bbbba_odBoxOk 4
      ⟨9991, 10247, 256, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od4_166 :
    m9t06u_01bbbba_odBoxOk 4
      ⟨10247, 10759, 256, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od4_167 :
    m9t06u_01bbbba_odBoxOk 4
      ⟨10759, 11271, 256, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od4_168 :
    m9t06u_01bbbba_odBoxOk 4
      ⟨22542, 23559, 512, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od4_169 :
    m9t06u_01bbbba_odBoxOk 4
      ⟨23559, 24576, 512, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od4_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t06u_01bbbba_pPos m9t06u_01bbbba_pNeg m9t06u_01bbbba_pPosCol m9t06u_01bbbba_pNegCol
      4135 4136 11170 11171 8000 4
      48 1
      1919 256 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t06u_01bbbba_pPos m9t06u_01bbbba_pNeg m9t06u_01bbbba_pPosCol m9t06u_01bbbba_pNegCol
      4135 4136 11170 11171 8000 4
      48 1
      5 1 (m9t06u_01bbbba_od4_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od4_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od4_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od4_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od4_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od4_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od4_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od4_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od4_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od4_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od4_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od4_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od4_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od4_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od4_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od4_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od4_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od4_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od4_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od4_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od4_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od4_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od4_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od4_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od4_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od4_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od4_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od4_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od4_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od4_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od4_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od4_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od4_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od4_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od4_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od4_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od4_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od4_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od4_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od4_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od4_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od4_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od4_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od4_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od4_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od4_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od4_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od4_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od4_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od4_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od4_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od4_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od4_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od4_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od4_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od4_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od4_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od4_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od4_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od4_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od4_59 <|
  hr
private theorem m9t06u_01bbbba_od4_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t06u_01bbbba_pPos m9t06u_01bbbba_pNeg m9t06u_01bbbba_pPosCol m9t06u_01bbbba_pNegCol
      4135 4136 11170 11171 8000 4
      48 1
      3143 256 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t06u_01bbbba_pPos m9t06u_01bbbba_pNeg m9t06u_01bbbba_pPosCol m9t06u_01bbbba_pNegCol
      4135 4136 11170 11171 8000 4
      48 1
      1919 256 (m9t06u_01bbbba_od4_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od4_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od4_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od4_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od4_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od4_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od4_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od4_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od4_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od4_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od4_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od4_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od4_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od4_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od4_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od4_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od4_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od4_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od4_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od4_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od4_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od4_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od4_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od4_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od4_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od4_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od4_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od4_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od4_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od4_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od4_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od4_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od4_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od4_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od4_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od4_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od4_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od4_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od4_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od4_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od4_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od4_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od4_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od4_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od4_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od4_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od4_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od4_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od4_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od4_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od4_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od4_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od4_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od4_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od4_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od4_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od4_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od4_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od4_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od4_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od4_119 <|
  hr
private theorem m9t06u_01bbbba_od4_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t06u_01bbbba_pPos m9t06u_01bbbba_pNeg m9t06u_01bbbba_pPosCol m9t06u_01bbbba_pNegCol
      4135 4136 11170 11171 8000 4
      48 1
      3143 256 m9t06u_01bbbba_od4_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od4_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od4_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od4_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od4_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od4_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od4_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od4_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od4_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od4_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od4_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od4_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od4_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od4_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od4_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od4_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od4_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od4_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od4_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od4_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od4_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od4_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od4_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od4_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od4_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od4_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od4_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od4_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od4_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od4_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od4_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od4_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od4_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od4_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od4_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od4_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od4_155 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od4_156 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od4_157 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od4_158 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od4_159 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od4_160 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od4_161 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od4_162 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od4_163 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od4_164 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od4_165 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od4_166 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od4_167 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od4_168 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od4_169 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m9t06u_01bbbba_od4_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t06u_01bbbba_pPos m9t06u_01bbbba_pNeg m9t06u_01bbbba_pPosCol m9t06u_01bbbba_pNegCol
      4135 4136 11170 11171 8000 4
      48 1
      5 1 m9t06u_01bbbba_od4_boxes = true :=
  m9t06u_01bbbba_od4_ok_s0 <|
  m9t06u_01bbbba_od4_ok_s1 <|
  m9t06u_01bbbba_od4_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
