/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DB5BH07bbCore

/-!
# Mixed Odd Chunk 4 for `[0.51805,0.5184]x[1.391094,1.3915]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [4..4]` for `b5bh_07bb` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b5bh_07bb_od4_0 :
    b5bh_07bb_odBoxOk 4
      ⟨80, 81, 16, 43, 12, 4, true⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od4_1 :
    b5bh_07bb_odBoxOk 4
      ⟨81, 82, 16, 43, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od4_2 :
    b5bh_07bb_odBoxOk 4
      ⟨82, 83, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od4_3 :
    b5bh_07bb_odBoxOk 4
      ⟨83, 84, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od4_4 :
    b5bh_07bb_odBoxOk 4
      ⟨42, 43, 8, 43, 12, 4, true⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od4_5 :
    b5bh_07bb_odBoxOk 4
      ⟨86, 87, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od4_6 :
    b5bh_07bb_odBoxOk 4
      ⟨87, 88, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od4_7 :
    b5bh_07bb_odBoxOk 4
      ⟨88, 89, 16, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od4_8 :
    b5bh_07bb_odBoxOk 4
      ⟨89, 90, 16, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od4_9 :
    b5bh_07bb_odBoxOk 4
      ⟨90, 91, 16, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od4_10 :
    b5bh_07bb_odBoxOk 4
      ⟨91, 92, 16, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od4_11 :
    b5bh_07bb_odBoxOk 4
      ⟨92, 93, 16, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od4_12 :
    b5bh_07bb_odBoxOk 4
      ⟨186, 187, 32, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od4_13 :
    b5bh_07bb_odBoxOk 4
      ⟨187, 188, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od4_14 :
    b5bh_07bb_odBoxOk 4
      ⟨188, 189, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od4_15 :
    b5bh_07bb_odBoxOk 4
      ⟨189, 190, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od4_16 :
    b5bh_07bb_odBoxOk 4
      ⟨190, 191, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od4_17 :
    b5bh_07bb_odBoxOk 4
      ⟨191, 192, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od4_18 :
    b5bh_07bb_odBoxOk 4
      ⟨192, 193, 32, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od4_19 :
    b5bh_07bb_odBoxOk 4
      ⟨386, 387, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od4_20 :
    b5bh_07bb_odBoxOk 4
      ⟨387, 388, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od4_21 :
    b5bh_07bb_odBoxOk 4
      ⟨388, 389, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od4_22 :
    b5bh_07bb_odBoxOk 4
      ⟨389, 390, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od4_23 :
    b5bh_07bb_odBoxOk 4
      ⟨780, 781, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od4_24 :
    b5bh_07bb_odBoxOk 4
      ⟨781, 782, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od4_25 :
    b5bh_07bb_odBoxOk 4
      ⟨782, 783, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od4_26 :
    b5bh_07bb_odBoxOk 4
      ⟨783, 784, 128, 42, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od4_27 :
    b5bh_07bb_odBoxOk 4
      ⟨1568, 1569, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od4_28 :
    b5bh_07bb_odBoxOk 4
      ⟨1569, 1570, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od4_29 :
    b5bh_07bb_odBoxOk 4
      ⟨1570, 1571, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od4_30 :
    b5bh_07bb_odBoxOk 4
      ⟨1571, 1572, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od4_31 :
    b5bh_07bb_odBoxOk 4
      ⟨1572, 1573, 256, 48, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od4_32 :
    b5bh_07bb_odBoxOk 4
      ⟨1573, 1575, 256, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od4_33 :
    b5bh_07bb_odBoxOk 4
      ⟨1575, 1577, 256, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od4_34 :
    b5bh_07bb_odBoxOk 4
      ⟨1577, 1579, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od4_35 :
    b5bh_07bb_odBoxOk 4
      ⟨1579, 1583, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od4_36 :
    b5bh_07bb_odBoxOk 4
      ⟨1583, 1587, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od4_37 :
    b5bh_07bb_odBoxOk 4
      ⟨1587, 1591, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od4_38 :
    b5bh_07bb_odBoxOk 4
      ⟨1591, 1595, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od4_39 :
    b5bh_07bb_odBoxOk 4
      ⟨1595, 1603, 256, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od4_40 :
    b5bh_07bb_odBoxOk 4
      ⟨1603, 1611, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od4_41 :
    b5bh_07bb_odBoxOk 4
      ⟨1611, 1619, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od4_42 :
    b5bh_07bb_odBoxOk 4
      ⟨1619, 1627, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od4_43 :
    b5bh_07bb_odBoxOk 4
      ⟨1627, 1635, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od4_44 :
    b5bh_07bb_odBoxOk 4
      ⟨1635, 1643, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od4_45 :
    b5bh_07bb_odBoxOk 4
      ⟨1643, 1659, 256, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od4_46 :
    b5bh_07bb_odBoxOk 4
      ⟨1659, 1675, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od4_47 :
    b5bh_07bb_odBoxOk 4
      ⟨1675, 1691, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od4_48 :
    b5bh_07bb_odBoxOk 4
      ⟨1691, 1707, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od4_49 :
    b5bh_07bb_odBoxOk 4
      ⟨1707, 1723, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od4_50 :
    b5bh_07bb_odBoxOk 4
      ⟨1723, 1739, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od4_51 :
    b5bh_07bb_odBoxOk 4
      ⟨1739, 1755, 256, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od4_52 :
    b5bh_07bb_odBoxOk 4
      ⟨1755, 1771, 256, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od4_53 :
    b5bh_07bb_odBoxOk 4
      ⟨1771, 1787, 256, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od4_54 :
    b5bh_07bb_odBoxOk 4
      ⟨1787, 1803, 256, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od4_55 :
    b5bh_07bb_odBoxOk 4
      ⟨1803, 1819, 256, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od4_56 :
    b5bh_07bb_odBoxOk 4
      ⟨1819, 1835, 256, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od4_57 :
    b5bh_07bb_odBoxOk 4
      ⟨1835, 1867, 256, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od4_58 :
    b5bh_07bb_odBoxOk 4
      ⟨1867, 1899, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od4_59 :
    b5bh_07bb_odBoxOk 4
      ⟨1899, 1931, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od4_60 :
    b5bh_07bb_odBoxOk 4
      ⟨1931, 1963, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od4_61 :
    b5bh_07bb_odBoxOk 4
      ⟨1963, 1995, 256, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od4_62 :
    b5bh_07bb_odBoxOk 4
      ⟨1995, 2027, 256, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od4_63 :
    b5bh_07bb_odBoxOk 4
      ⟨2027, 2059, 256, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od4_64 :
    b5bh_07bb_odBoxOk 4
      ⟨2059, 2091, 256, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od4_65 :
    b5bh_07bb_odBoxOk 4
      ⟨2091, 2123, 256, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od4_66 :
    b5bh_07bb_odBoxOk 4
      ⟨2123, 2155, 256, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od4_67 :
    b5bh_07bb_odBoxOk 4
      ⟨2155, 2187, 256, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od4_68 :
    b5bh_07bb_odBoxOk 4
      ⟨2187, 2219, 256, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od4_69 :
    b5bh_07bb_odBoxOk 4
      ⟨2219, 2251, 256, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od4_70 :
    b5bh_07bb_odBoxOk 4
      ⟨2251, 2283, 256, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od4_71 :
    b5bh_07bb_odBoxOk 4
      ⟨2283, 2315, 256, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od4_72 :
    b5bh_07bb_odBoxOk 4
      ⟨2315, 2347, 256, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od4_73 :
    b5bh_07bb_odBoxOk 4
      ⟨2347, 2379, 256, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od4_74 :
    b5bh_07bb_odBoxOk 4
      ⟨2379, 2411, 256, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od4_75 :
    b5bh_07bb_odBoxOk 4
      ⟨2411, 2443, 256, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od4_76 :
    b5bh_07bb_odBoxOk 4
      ⟨2443, 2459, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od4_77 :
    b5bh_07bb_odBoxOk 4
      ⟨2459, 2475, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od4_78 :
    b5bh_07bb_odBoxOk 4
      ⟨2475, 2491, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od4_79 :
    b5bh_07bb_odBoxOk 4
      ⟨2491, 2507, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od4_80 :
    b5bh_07bb_odBoxOk 4
      ⟨2507, 2523, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od4_81 :
    b5bh_07bb_odBoxOk 4
      ⟨2523, 2539, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od4_82 :
    b5bh_07bb_odBoxOk 4
      ⟨2539, 2555, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od4_83 :
    b5bh_07bb_odBoxOk 4
      ⟨2555, 2571, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od4_84 :
    b5bh_07bb_odBoxOk 4
      ⟨2571, 2587, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od4_85 :
    b5bh_07bb_odBoxOk 4
      ⟨2587, 2603, 256, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od4_86 :
    b5bh_07bb_odBoxOk 4
      ⟨2603, 2619, 256, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od4_87 :
    b5bh_07bb_odBoxOk 4
      ⟨2619, 2635, 256, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od4_88 :
    b5bh_07bb_odBoxOk 4
      ⟨2635, 2651, 256, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od4_89 :
    b5bh_07bb_odBoxOk 4
      ⟨2651, 2667, 256, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od4_90 :
    b5bh_07bb_odBoxOk 4
      ⟨2667, 2683, 256, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od4_91 :
    b5bh_07bb_odBoxOk 4
      ⟨2683, 2699, 256, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od4_92 :
    b5bh_07bb_odBoxOk 4
      ⟨2699, 2715, 256, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od4_93 :
    b5bh_07bb_odBoxOk 4
      ⟨2715, 2731, 256, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od4_94 :
    b5bh_07bb_odBoxOk 4
      ⟨2731, 2747, 256, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od4_95 :
    b5bh_07bb_odBoxOk 4
      ⟨2747, 2763, 256, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od4_96 :
    b5bh_07bb_odBoxOk 4
      ⟨2763, 2779, 256, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od4_97 :
    b5bh_07bb_odBoxOk 4
      ⟨2779, 2795, 256, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od4_98 :
    b5bh_07bb_odBoxOk 4
      ⟨2795, 2811, 256, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od4_99 :
    b5bh_07bb_odBoxOk 4
      ⟨2811, 2827, 256, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od4_100 :
    b5bh_07bb_odBoxOk 4
      ⟨2827, 2843, 256, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od4_101 :
    b5bh_07bb_odBoxOk 4
      ⟨2843, 2859, 256, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od4_102 :
    b5bh_07bb_odBoxOk 4
      ⟨2859, 2875, 256, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od4_103 :
    b5bh_07bb_odBoxOk 4
      ⟨2875, 2891, 256, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od4_104 :
    b5bh_07bb_odBoxOk 4
      ⟨2891, 2907, 256, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od4_105 :
    b5bh_07bb_odBoxOk 4
      ⟨2907, 2923, 256, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od4_106 :
    b5bh_07bb_odBoxOk 4
      ⟨2923, 2939, 256, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od4_107 :
    b5bh_07bb_odBoxOk 4
      ⟨2939, 2955, 256, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od4_108 :
    b5bh_07bb_odBoxOk 4
      ⟨2955, 2971, 256, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od4_109 :
    b5bh_07bb_odBoxOk 4
      ⟨2971, 2987, 256, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od4_110 :
    b5bh_07bb_odBoxOk 4
      ⟨2987, 3003, 256, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od4_111 :
    b5bh_07bb_odBoxOk 4
      ⟨3003, 3035, 256, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od4_112 :
    b5bh_07bb_odBoxOk 4
      ⟨3035, 3067, 256, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od4_113 :
    b5bh_07bb_odBoxOk 4
      ⟨3067, 3099, 256, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od4_114 :
    b5bh_07bb_odBoxOk 4
      ⟨3099, 3131, 256, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od4_115 :
    b5bh_07bb_odBoxOk 4
      ⟨3131, 3163, 256, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od4_116 :
    b5bh_07bb_odBoxOk 4
      ⟨3163, 3195, 256, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od4_117 :
    b5bh_07bb_odBoxOk 4
      ⟨3195, 3227, 256, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od4_118 :
    b5bh_07bb_odBoxOk 4
      ⟨3227, 3259, 256, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od4_119 :
    b5bh_07bb_odBoxOk 4
      ⟨3259, 3291, 256, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od4_120 :
    b5bh_07bb_odBoxOk 4
      ⟨3291, 3323, 256, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od4_121 :
    b5bh_07bb_odBoxOk 4
      ⟨3323, 3355, 256, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od4_122 :
    b5bh_07bb_odBoxOk 4
      ⟨3355, 3387, 256, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od4_123 :
    b5bh_07bb_odBoxOk 4
      ⟨3387, 3419, 256, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od4_124 :
    b5bh_07bb_odBoxOk 4
      ⟨3419, 3483, 256, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od4_125 :
    b5bh_07bb_odBoxOk 4
      ⟨3483, 3547, 256, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od4_126 :
    b5bh_07bb_odBoxOk 4
      ⟨3547, 3611, 256, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od4_127 :
    b5bh_07bb_odBoxOk 4
      ⟨3611, 3675, 256, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od4_128 :
    b5bh_07bb_odBoxOk 4
      ⟨3675, 3739, 256, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od4_129 :
    b5bh_07bb_odBoxOk 4
      ⟨3739, 3803, 256, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od4_130 :
    b5bh_07bb_odBoxOk 4
      ⟨3803, 3867, 256, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od4_131 :
    b5bh_07bb_odBoxOk 4
      ⟨3867, 3931, 256, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od4_132 :
    b5bh_07bb_odBoxOk 4
      ⟨3931, 3995, 256, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od4_133 :
    b5bh_07bb_odBoxOk 4
      ⟨3995, 4059, 256, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od4_134 :
    b5bh_07bb_odBoxOk 4
      ⟨4059, 4123, 256, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od4_135 :
    b5bh_07bb_odBoxOk 4
      ⟨4123, 4187, 256, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od4_136 :
    b5bh_07bb_odBoxOk 4
      ⟨4187, 4251, 256, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od4_137 :
    b5bh_07bb_odBoxOk 4
      ⟨4251, 4315, 256, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od4_138 :
    b5bh_07bb_odBoxOk 4
      ⟨4315, 4443, 256, 32, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od4_139 :
    b5bh_07bb_odBoxOk 4
      ⟨4443, 4571, 256, 31, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od4_140 :
    b5bh_07bb_odBoxOk 4
      ⟨4571, 4699, 256, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od4_141 :
    b5bh_07bb_odBoxOk 4
      ⟨4699, 4827, 256, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od4_142 :
    b5bh_07bb_odBoxOk 4
      ⟨4827, 4955, 256, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od4_143 :
    b5bh_07bb_odBoxOk 4
      ⟨4955, 5083, 256, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od4_144 :
    b5bh_07bb_odBoxOk 4
      ⟨5083, 5211, 256, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od4_145 :
    b5bh_07bb_odBoxOk 4
      ⟨5211, 5339, 256, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od4_146 :
    b5bh_07bb_odBoxOk 4
      ⟨5339, 5467, 256, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od4_147 :
    b5bh_07bb_odBoxOk 4
      ⟨5467, 5595, 256, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od4_148 :
    b5bh_07bb_odBoxOk 4
      ⟨5595, 5723, 256, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od4_149 :
    b5bh_07bb_odBoxOk 4
      ⟨5723, 5851, 256, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od4_150 :
    b5bh_07bb_odBoxOk 4
      ⟨5851, 5979, 256, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od4_151 :
    b5bh_07bb_odBoxOk 4
      ⟨5979, 6107, 256, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od4_152 :
    b5bh_07bb_odBoxOk 4
      ⟨6107, 6235, 256, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od4_153 :
    b5bh_07bb_odBoxOk 4
      ⟨6235, 6363, 256, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od4_154 :
    b5bh_07bb_odBoxOk 4
      ⟨6363, 6619, 256, 24, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od4_155 :
    b5bh_07bb_odBoxOk 4
      ⟨6619, 6875, 256, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od4_156 :
    b5bh_07bb_odBoxOk 4
      ⟨6875, 7131, 256, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od4_157 :
    b5bh_07bb_odBoxOk 4
      ⟨7131, 7387, 256, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od4_158 :
    b5bh_07bb_odBoxOk 4
      ⟨7387, 7643, 256, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od4_159 :
    b5bh_07bb_odBoxOk 4
      ⟨7643, 7899, 256, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od4_160 :
    b5bh_07bb_odBoxOk 4
      ⟨7899, 8155, 256, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od4_161 :
    b5bh_07bb_odBoxOk 4
      ⟨8155, 8411, 256, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od4_162 :
    b5bh_07bb_odBoxOk 4
      ⟨8411, 8667, 256, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od4_163 :
    b5bh_07bb_odBoxOk 4
      ⟨8667, 8923, 256, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od4_164 :
    b5bh_07bb_odBoxOk 4
      ⟨8923, 9179, 256, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od4_165 :
    b5bh_07bb_odBoxOk 4
      ⟨9179, 9435, 256, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od4_166 :
    b5bh_07bb_odBoxOk 4
      ⟨9435, 9691, 256, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od4_167 :
    b5bh_07bb_odBoxOk 4
      ⟨9691, 9947, 256, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od4_168 :
    b5bh_07bb_odBoxOk 4
      ⟨9947, 10203, 256, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od4_169 :
    b5bh_07bb_odBoxOk 4
      ⟨10203, 10459, 256, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od4_170 :
    b5bh_07bb_odBoxOk 4
      ⟨10459, 10971, 256, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od4_171 :
    b5bh_07bb_odBoxOk 4
      ⟨10971, 11483, 256, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od4_172 :
    b5bh_07bb_odBoxOk 4
      ⟨22966, 23771, 512, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od4_173 :
    b5bh_07bb_odBoxOk 4
      ⟨23771, 24576, 512, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od4_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bh_07bb_pPos b5bh_07bb_pNeg b5bh_07bb_pPosCol b5bh_07bb_pNegCol
      82888 82944 222575 222640 160000 4
      48 1
      1931 256 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bh_07bb_pPos b5bh_07bb_pNeg b5bh_07bb_pPosCol b5bh_07bb_pNegCol
      82888 82944 222575 222640 160000 4
      48 1
      5 1 (b5bh_07bb_od4_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od4_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od4_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od4_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od4_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od4_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od4_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od4_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od4_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od4_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od4_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od4_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od4_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od4_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od4_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od4_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od4_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od4_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od4_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od4_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od4_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od4_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od4_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od4_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od4_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od4_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od4_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od4_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od4_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od4_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od4_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od4_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od4_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od4_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od4_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od4_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od4_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od4_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od4_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od4_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od4_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od4_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od4_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od4_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od4_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od4_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od4_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od4_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od4_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od4_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od4_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od4_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od4_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od4_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od4_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od4_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od4_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od4_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od4_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od4_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od4_59 <|
  hr
private theorem b5bh_07bb_od4_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bh_07bb_pPos b5bh_07bb_pNeg b5bh_07bb_pPosCol b5bh_07bb_pNegCol
      82888 82944 222575 222640 160000 4
      48 1
      3291 256 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bh_07bb_pPos b5bh_07bb_pNeg b5bh_07bb_pPosCol b5bh_07bb_pNegCol
      82888 82944 222575 222640 160000 4
      48 1
      1931 256 (b5bh_07bb_od4_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od4_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od4_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od4_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od4_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od4_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od4_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od4_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od4_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od4_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od4_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od4_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od4_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od4_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od4_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od4_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od4_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od4_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od4_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od4_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od4_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od4_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od4_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od4_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od4_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od4_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od4_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od4_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od4_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od4_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od4_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od4_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od4_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od4_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od4_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od4_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od4_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od4_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od4_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od4_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od4_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od4_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od4_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od4_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od4_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od4_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od4_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od4_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od4_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od4_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od4_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od4_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od4_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od4_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od4_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od4_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od4_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od4_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od4_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od4_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od4_119 <|
  hr
private theorem b5bh_07bb_od4_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bh_07bb_pPos b5bh_07bb_pNeg b5bh_07bb_pPosCol b5bh_07bb_pNegCol
      82888 82944 222575 222640 160000 4
      48 1
      3291 256 b5bh_07bb_od4_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od4_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od4_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od4_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od4_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od4_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od4_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od4_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od4_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od4_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od4_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od4_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od4_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od4_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od4_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od4_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od4_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od4_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od4_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od4_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od4_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od4_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od4_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od4_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od4_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od4_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od4_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od4_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od4_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od4_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od4_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od4_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od4_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od4_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od4_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od4_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od4_155 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od4_156 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od4_157 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od4_158 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od4_159 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od4_160 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od4_161 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od4_162 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od4_163 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od4_164 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od4_165 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od4_166 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od4_167 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od4_168 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od4_169 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od4_170 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od4_171 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od4_172 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od4_173 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem b5bh_07bb_od4_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bh_07bb_pPos b5bh_07bb_pNeg b5bh_07bb_pPosCol b5bh_07bb_pNegCol
      82888 82944 222575 222640 160000 4
      48 1
      5 1 b5bh_07bb_od4_boxes = true :=
  b5bh_07bb_od4_ok_s0 <|
  b5bh_07bb_od4_ok_s1 <|
  b5bh_07bb_od4_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
