/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R102bbabaaCore

/-!
# Mixed Odd Chunk 1 for `[0.518312,0.518356]x[1.3965,1.396625]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [1..1]` for `b6r1_02bbabaa` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b6r1_02bbabaa_od1_0 :
    b6r1_02bbabaa_odBoxOk 1
      ⟨512, 513, 256, 52, 17, 1, true⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od1_1 :
    b6r1_02bbabaa_odBoxOk 1
      ⟨513, 515, 256, 46, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od1_2 :
    b6r1_02bbabaa_odBoxOk 1
      ⟨515, 519, 256, 46, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od1_3 :
    b6r1_02bbabaa_odBoxOk 1
      ⟨519, 527, 256, 46, 11, 3, true⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od1_4 :
    b6r1_02bbabaa_odBoxOk 1
      ⟨527, 543, 256, 46, 10, 3, true⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od1_5 :
    b6r1_02bbabaa_odBoxOk 1
      ⟨543, 575, 256, 46, 10, 3, true⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od1_6 :
    b6r1_02bbabaa_odBoxOk 1
      ⟨575, 607, 256, 46, 11, 0, true⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od1_7 :
    b6r1_02bbabaa_odBoxOk 1
      ⟨607, 639, 256, 46, 10, 0, true⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od1_8 :
    b6r1_02bbabaa_odBoxOk 1
      ⟨639, 671, 256, 46, 9, 0, true⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od1_9 :
    b6r1_02bbabaa_odBoxOk 1
      ⟨671, 703, 256, 46, 9, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od1_10 :
    b6r1_02bbabaa_odBoxOk 1
      ⟨703, 735, 256, 46, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od1_11 :
    b6r1_02bbabaa_odBoxOk 1
      ⟨735, 767, 256, 46, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od1_12 :
    b6r1_02bbabaa_odBoxOk 1
      ⟨767, 799, 256, 46, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od1_13 :
    b6r1_02bbabaa_odBoxOk 1
      ⟨799, 831, 256, 45, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od1_14 :
    b6r1_02bbabaa_odBoxOk 1
      ⟨831, 863, 256, 45, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od1_15 :
    b6r1_02bbabaa_odBoxOk 1
      ⟨863, 895, 256, 45, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od1_16 :
    b6r1_02bbabaa_odBoxOk 1
      ⟨895, 927, 256, 45, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od1_17 :
    b6r1_02bbabaa_odBoxOk 1
      ⟨927, 959, 256, 45, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od1_18 :
    b6r1_02bbabaa_odBoxOk 1
      ⟨959, 991, 256, 45, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od1_19 :
    b6r1_02bbabaa_odBoxOk 1
      ⟨991, 1023, 256, 45, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od1_20 :
    b6r1_02bbabaa_odBoxOk 1
      ⟨1023, 1055, 256, 45, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od1_21 :
    b6r1_02bbabaa_odBoxOk 1
      ⟨1055, 1087, 256, 44, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od1_22 :
    b6r1_02bbabaa_odBoxOk 1
      ⟨1087, 1119, 256, 44, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od1_23 :
    b6r1_02bbabaa_odBoxOk 1
      ⟨1119, 1151, 256, 44, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od1_24 :
    b6r1_02bbabaa_odBoxOk 1
      ⟨1151, 1183, 256, 44, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od1_25 :
    b6r1_02bbabaa_odBoxOk 1
      ⟨1183, 1215, 256, 44, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od1_26 :
    b6r1_02bbabaa_odBoxOk 1
      ⟨1215, 1247, 256, 44, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od1_27 :
    b6r1_02bbabaa_odBoxOk 1
      ⟨1247, 1279, 256, 44, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od1_28 :
    b6r1_02bbabaa_odBoxOk 1
      ⟨1279, 1311, 256, 44, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od1_29 :
    b6r1_02bbabaa_odBoxOk 1
      ⟨1311, 1343, 256, 43, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od1_30 :
    b6r1_02bbabaa_odBoxOk 1
      ⟨1343, 1375, 256, 43, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od1_31 :
    b6r1_02bbabaa_odBoxOk 1
      ⟨1375, 1407, 256, 43, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od1_32 :
    b6r1_02bbabaa_odBoxOk 1
      ⟨1407, 1439, 256, 43, 9, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od1_33 :
    b6r1_02bbabaa_odBoxOk 1
      ⟨1439, 1471, 256, 43, 9, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od1_34 :
    b6r1_02bbabaa_odBoxOk 1
      ⟨1471, 1503, 256, 43, 9, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od1_35 :
    b6r1_02bbabaa_odBoxOk 1
      ⟨1503, 1535, 256, 43, 9, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od1_36 :
    b6r1_02bbabaa_odBoxOk 1
      ⟨1535, 1567, 256, 43, 9, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od1_37 :
    b6r1_02bbabaa_odBoxOk 1
      ⟨1567, 1599, 256, 42, 10, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od1_38 :
    b6r1_02bbabaa_odBoxOk 1
      ⟨1599, 1631, 256, 42, 11, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od1_39 :
    b6r1_02bbabaa_odBoxOk 1
      ⟨1631, 1663, 256, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od1_40 :
    b6r1_02bbabaa_odBoxOk 1
      ⟨1663, 1695, 256, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od1_41 :
    b6r1_02bbabaa_odBoxOk 1
      ⟨1695, 1727, 256, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od1_42 :
    b6r1_02bbabaa_odBoxOk 1
      ⟨1727, 1759, 256, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od1_43 :
    b6r1_02bbabaa_odBoxOk 1
      ⟨1759, 1791, 256, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od1_44 :
    b6r1_02bbabaa_odBoxOk 1
      ⟨1791, 1823, 256, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od1_45 :
    b6r1_02bbabaa_odBoxOk 1
      ⟨1823, 1855, 256, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od1_46 :
    b6r1_02bbabaa_odBoxOk 1
      ⟨1855, 1887, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od1_47 :
    b6r1_02bbabaa_odBoxOk 1
      ⟨1887, 1919, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od1_48 :
    b6r1_02bbabaa_odBoxOk 1
      ⟨1919, 1951, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od1_49 :
    b6r1_02bbabaa_odBoxOk 1
      ⟨1951, 1983, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od1_50 :
    b6r1_02bbabaa_odBoxOk 1
      ⟨1983, 2015, 256, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od1_51 :
    b6r1_02bbabaa_odBoxOk 1
      ⟨2015, 2047, 256, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od1_52 :
    b6r1_02bbabaa_odBoxOk 1
      ⟨2047, 2063, 256, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od1_53 :
    b6r1_02bbabaa_odBoxOk 1
      ⟨2063, 2079, 256, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od1_54 :
    b6r1_02bbabaa_odBoxOk 1
      ⟨2079, 2095, 256, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od1_55 :
    b6r1_02bbabaa_odBoxOk 1
      ⟨2095, 2111, 256, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od1_56 :
    b6r1_02bbabaa_odBoxOk 1
      ⟨2111, 2127, 256, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od1_57 :
    b6r1_02bbabaa_odBoxOk 1
      ⟨2127, 2143, 256, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od1_58 :
    b6r1_02bbabaa_odBoxOk 1
      ⟨2143, 2159, 256, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od1_59 :
    b6r1_02bbabaa_odBoxOk 1
      ⟨2159, 2175, 256, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od1_60 :
    b6r1_02bbabaa_odBoxOk 1
      ⟨2175, 2191, 256, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od1_61 :
    b6r1_02bbabaa_odBoxOk 1
      ⟨2191, 2207, 256, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od1_62 :
    b6r1_02bbabaa_odBoxOk 1
      ⟨2207, 2223, 256, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od1_63 :
    b6r1_02bbabaa_odBoxOk 1
      ⟨2223, 2239, 256, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od1_64 :
    b6r1_02bbabaa_odBoxOk 1
      ⟨2239, 2255, 256, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od1_65 :
    b6r1_02bbabaa_odBoxOk 1
      ⟨2255, 2271, 256, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od1_66 :
    b6r1_02bbabaa_odBoxOk 1
      ⟨2271, 2279, 256, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od1_67 :
    b6r1_02bbabaa_odBoxOk 1
      ⟨2279, 2287, 256, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od1_68 :
    b6r1_02bbabaa_odBoxOk 1
      ⟨2287, 2295, 256, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od1_69 :
    b6r1_02bbabaa_odBoxOk 1
      ⟨2295, 2303, 256, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od1_70 :
    b6r1_02bbabaa_odBoxOk 1
      ⟨2303, 2311, 256, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od1_71 :
    b6r1_02bbabaa_odBoxOk 1
      ⟨2311, 2319, 256, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od1_72 :
    b6r1_02bbabaa_odBoxOk 1
      ⟨2319, 2327, 256, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od1_73 :
    b6r1_02bbabaa_odBoxOk 1
      ⟨2327, 2335, 256, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od1_74 :
    b6r1_02bbabaa_odBoxOk 1
      ⟨2335, 2343, 256, 39, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od1_75 :
    b6r1_02bbabaa_odBoxOk 1
      ⟨2343, 2351, 256, 39, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od1_76 :
    b6r1_02bbabaa_odBoxOk 1
      ⟨2351, 2359, 256, 39, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od1_77 :
    b6r1_02bbabaa_odBoxOk 1
      ⟨2359, 2363, 256, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od1_78 :
    b6r1_02bbabaa_odBoxOk 1
      ⟨2363, 2367, 256, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od1_79 :
    b6r1_02bbabaa_odBoxOk 1
      ⟨2367, 2371, 256, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od1_80 :
    b6r1_02bbabaa_odBoxOk 1
      ⟨2371, 2375, 256, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od1_81 :
    b6r1_02bbabaa_odBoxOk 1
      ⟨2375, 2379, 256, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od1_82 :
    b6r1_02bbabaa_odBoxOk 1
      ⟨2379, 2383, 256, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od1_83 :
    b6r1_02bbabaa_odBoxOk 1
      ⟨2383, 2387, 256, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od1_84 :
    b6r1_02bbabaa_odBoxOk 1
      ⟨2387, 2391, 256, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od1_85 :
    b6r1_02bbabaa_odBoxOk 1
      ⟨2391, 2395, 256, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od1_86 :
    b6r1_02bbabaa_odBoxOk 1
      ⟨2395, 2403, 256, 39, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od1_87 :
    b6r1_02bbabaa_odBoxOk 1
      ⟨2403, 2411, 256, 39, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od1_88 :
    b6r1_02bbabaa_odBoxOk 1
      ⟨2411, 2419, 256, 39, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od1_89 :
    b6r1_02bbabaa_odBoxOk 1
      ⟨2419, 2427, 256, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od1_90 :
    b6r1_02bbabaa_odBoxOk 1
      ⟨2427, 2435, 256, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od1_91 :
    b6r1_02bbabaa_odBoxOk 1
      ⟨2435, 2443, 256, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od1_92 :
    b6r1_02bbabaa_odBoxOk 1
      ⟨2443, 2451, 256, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od1_93 :
    b6r1_02bbabaa_odBoxOk 1
      ⟨2451, 2459, 256, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od1_94 :
    b6r1_02bbabaa_odBoxOk 1
      ⟨2459, 2467, 256, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od1_95 :
    b6r1_02bbabaa_odBoxOk 1
      ⟨2467, 2475, 256, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od1_96 :
    b6r1_02bbabaa_odBoxOk 1
      ⟨2475, 2491, 256, 39, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od1_97 :
    b6r1_02bbabaa_odBoxOk 1
      ⟨2491, 2507, 256, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od1_98 :
    b6r1_02bbabaa_odBoxOk 1
      ⟨2507, 2523, 256, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od1_99 :
    b6r1_02bbabaa_odBoxOk 1
      ⟨2523, 2539, 256, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od1_100 :
    b6r1_02bbabaa_odBoxOk 1
      ⟨2539, 2555, 256, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od1_101 :
    b6r1_02bbabaa_odBoxOk 1
      ⟨2555, 2571, 256, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od1_102 :
    b6r1_02bbabaa_odBoxOk 1
      ⟨2571, 2587, 256, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od1_103 :
    b6r1_02bbabaa_odBoxOk 1
      ⟨2587, 2603, 256, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od1_104 :
    b6r1_02bbabaa_odBoxOk 1
      ⟨2603, 2619, 256, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od1_105 :
    b6r1_02bbabaa_odBoxOk 1
      ⟨2619, 2635, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od1_106 :
    b6r1_02bbabaa_odBoxOk 1
      ⟨2635, 2651, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od1_107 :
    b6r1_02bbabaa_odBoxOk 1
      ⟨2651, 2683, 256, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od1_108 :
    b6r1_02bbabaa_odBoxOk 1
      ⟨2683, 2715, 256, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od1_109 :
    b6r1_02bbabaa_odBoxOk 1
      ⟨2715, 2747, 256, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od1_110 :
    b6r1_02bbabaa_odBoxOk 1
      ⟨2747, 2779, 256, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od1_111 :
    b6r1_02bbabaa_odBoxOk 1
      ⟨2779, 2811, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od1_112 :
    b6r1_02bbabaa_odBoxOk 1
      ⟨2811, 2843, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od1_113 :
    b6r1_02bbabaa_odBoxOk 1
      ⟨2843, 2875, 256, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od1_114 :
    b6r1_02bbabaa_odBoxOk 1
      ⟨2875, 2907, 256, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od1_115 :
    b6r1_02bbabaa_odBoxOk 1
      ⟨2907, 2939, 256, 37, 9, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od1_116 :
    b6r1_02bbabaa_odBoxOk 1
      ⟨2939, 2971, 256, 37, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od1_117 :
    b6r1_02bbabaa_odBoxOk 1
      ⟨2971, 3003, 256, 37, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od1_118 :
    b6r1_02bbabaa_odBoxOk 1
      ⟨3003, 3035, 256, 37, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od1_119 :
    b6r1_02bbabaa_odBoxOk 1
      ⟨3035, 3067, 256, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od1_120 :
    b6r1_02bbabaa_odBoxOk 1
      ⟨3067, 3099, 256, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od1_121 :
    b6r1_02bbabaa_odBoxOk 1
      ⟨3099, 3163, 256, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od1_122 :
    b6r1_02bbabaa_odBoxOk 1
      ⟨3163, 3227, 256, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od1_123 :
    b6r1_02bbabaa_odBoxOk 1
      ⟨3227, 3291, 256, 36, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od1_124 :
    b6r1_02bbabaa_odBoxOk 1
      ⟨3291, 3355, 256, 36, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od1_125 :
    b6r1_02bbabaa_odBoxOk 1
      ⟨3355, 3419, 256, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od1_126 :
    b6r1_02bbabaa_odBoxOk 1
      ⟨3419, 3483, 256, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od1_127 :
    b6r1_02bbabaa_odBoxOk 1
      ⟨3483, 3547, 256, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od1_128 :
    b6r1_02bbabaa_odBoxOk 1
      ⟨3547, 3611, 256, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od1_129 :
    b6r1_02bbabaa_odBoxOk 1
      ⟨3611, 3675, 256, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od1_130 :
    b6r1_02bbabaa_odBoxOk 1
      ⟨3675, 3739, 256, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od1_131 :
    b6r1_02bbabaa_odBoxOk 1
      ⟨3739, 3803, 256, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od1_132 :
    b6r1_02bbabaa_odBoxOk 1
      ⟨3803, 3867, 256, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od1_133 :
    b6r1_02bbabaa_odBoxOk 1
      ⟨3867, 3931, 256, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od1_134 :
    b6r1_02bbabaa_odBoxOk 1
      ⟨3931, 3995, 256, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od1_135 :
    b6r1_02bbabaa_odBoxOk 1
      ⟨3995, 4059, 256, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od1_136 :
    b6r1_02bbabaa_odBoxOk 1
      ⟨4059, 4123, 256, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od1_137 :
    b6r1_02bbabaa_odBoxOk 1
      ⟨4123, 4251, 256, 32, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od1_138 :
    b6r1_02bbabaa_odBoxOk 1
      ⟨4251, 4379, 256, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od1_139 :
    b6r1_02bbabaa_odBoxOk 1
      ⟨4379, 4507, 256, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od1_140 :
    b6r1_02bbabaa_odBoxOk 1
      ⟨4507, 4635, 256, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od1_141 :
    b6r1_02bbabaa_odBoxOk 1
      ⟨4635, 4763, 256, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od1_142 :
    b6r1_02bbabaa_odBoxOk 1
      ⟨4763, 4891, 256, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od1_143 :
    b6r1_02bbabaa_odBoxOk 1
      ⟨4891, 5019, 256, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od1_144 :
    b6r1_02bbabaa_odBoxOk 1
      ⟨5019, 5147, 256, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od1_145 :
    b6r1_02bbabaa_odBoxOk 1
      ⟨5147, 5275, 256, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od1_146 :
    b6r1_02bbabaa_odBoxOk 1
      ⟨5275, 5403, 256, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od1_147 :
    b6r1_02bbabaa_odBoxOk 1
      ⟨5403, 5531, 256, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od1_148 :
    b6r1_02bbabaa_odBoxOk 1
      ⟨5531, 5659, 256, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od1_149 :
    b6r1_02bbabaa_odBoxOk 1
      ⟨5659, 5787, 256, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od1_150 :
    b6r1_02bbabaa_odBoxOk 1
      ⟨5787, 5915, 256, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od1_151 :
    b6r1_02bbabaa_odBoxOk 1
      ⟨5915, 6043, 256, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od1_152 :
    b6r1_02bbabaa_odBoxOk 1
      ⟨6043, 6171, 256, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od1_153 :
    b6r1_02bbabaa_odBoxOk 1
      ⟨6171, 6299, 256, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od1_154 :
    b6r1_02bbabaa_odBoxOk 1
      ⟨6299, 6427, 256, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od1_155 :
    b6r1_02bbabaa_odBoxOk 1
      ⟨6427, 6683, 256, 23, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od1_156 :
    b6r1_02bbabaa_odBoxOk 1
      ⟨6683, 6939, 256, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od1_157 :
    b6r1_02bbabaa_odBoxOk 1
      ⟨6939, 7195, 256, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od1_158 :
    b6r1_02bbabaa_odBoxOk 1
      ⟨7195, 7451, 256, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od1_159 :
    b6r1_02bbabaa_odBoxOk 1
      ⟨7451, 7707, 256, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od1_160 :
    b6r1_02bbabaa_odBoxOk 1
      ⟨7707, 7963, 256, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od1_161 :
    b6r1_02bbabaa_odBoxOk 1
      ⟨7963, 8219, 256, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od1_162 :
    b6r1_02bbabaa_odBoxOk 1
      ⟨8219, 8475, 256, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od1_163 :
    b6r1_02bbabaa_odBoxOk 1
      ⟨8475, 8731, 256, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od1_164 :
    b6r1_02bbabaa_odBoxOk 1
      ⟨8731, 8987, 256, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od1_165 :
    b6r1_02bbabaa_odBoxOk 1
      ⟨8987, 9243, 256, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od1_166 :
    b6r1_02bbabaa_odBoxOk 1
      ⟨9243, 9499, 256, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od1_167 :
    b6r1_02bbabaa_odBoxOk 1
      ⟨9499, 9755, 256, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od1_168 :
    b6r1_02bbabaa_odBoxOk 1
      ⟨9755, 10011, 256, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od1_169 :
    b6r1_02bbabaa_odBoxOk 1
      ⟨10011, 10267, 256, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od1_170 :
    b6r1_02bbabaa_odBoxOk 1
      ⟨10267, 10523, 256, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od1_171 :
    b6r1_02bbabaa_odBoxOk 1
      ⟨10523, 10779, 256, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od1_172 :
    b6r1_02bbabaa_odBoxOk 1
      ⟨10779, 11035, 256, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od1_173 :
    b6r1_02bbabaa_odBoxOk 1
      ⟨11035, 11291, 256, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od1_174 :
    b6r1_02bbabaa_odBoxOk 1
      ⟨11291, 11803, 256, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od1_175 :
    b6r1_02bbabaa_odBoxOk 1
      ⟨11803, 12288, 256, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od1_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r1_02bbabaa_pPos b6r1_02bbabaa_pNeg b6r1_02bbabaa_pPosCol b6r1_02bbabaa_pNegCol
      82930 82937 223440 223460 160000 1
      48 1
      2175 256 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r1_02bbabaa_pPos b6r1_02bbabaa_pNeg b6r1_02bbabaa_pPosCol b6r1_02bbabaa_pNegCol
      82930 82937 223440 223460 160000 1
      48 1
      2 1 (b6r1_02bbabaa_od1_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od1_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od1_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od1_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od1_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od1_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od1_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od1_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od1_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od1_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od1_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od1_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od1_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od1_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od1_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od1_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od1_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od1_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od1_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od1_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od1_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od1_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od1_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od1_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od1_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od1_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od1_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od1_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od1_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od1_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od1_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od1_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od1_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od1_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od1_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od1_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od1_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od1_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od1_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od1_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od1_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od1_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od1_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od1_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od1_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od1_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od1_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od1_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od1_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od1_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od1_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od1_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od1_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od1_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od1_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od1_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od1_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od1_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od1_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od1_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od1_59 <|
  hr
private theorem b6r1_02bbabaa_od1_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r1_02bbabaa_pPos b6r1_02bbabaa_pNeg b6r1_02bbabaa_pPosCol b6r1_02bbabaa_pNegCol
      82930 82937 223440 223460 160000 1
      48 1
      3067 256 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r1_02bbabaa_pPos b6r1_02bbabaa_pNeg b6r1_02bbabaa_pPosCol b6r1_02bbabaa_pNegCol
      82930 82937 223440 223460 160000 1
      48 1
      2175 256 (b6r1_02bbabaa_od1_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od1_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od1_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od1_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od1_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od1_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od1_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od1_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od1_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od1_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od1_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od1_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od1_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od1_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od1_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od1_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od1_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od1_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od1_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od1_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od1_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od1_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od1_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od1_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od1_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od1_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od1_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od1_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od1_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od1_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od1_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od1_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od1_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od1_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od1_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od1_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od1_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od1_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od1_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od1_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od1_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od1_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od1_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od1_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od1_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od1_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od1_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od1_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od1_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od1_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od1_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od1_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od1_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od1_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od1_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od1_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od1_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od1_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od1_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od1_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od1_119 <|
  hr
private theorem b6r1_02bbabaa_od1_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r1_02bbabaa_pPos b6r1_02bbabaa_pNeg b6r1_02bbabaa_pPosCol b6r1_02bbabaa_pNegCol
      82930 82937 223440 223460 160000 1
      48 1
      3067 256 b6r1_02bbabaa_od1_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od1_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od1_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od1_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od1_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od1_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od1_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od1_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od1_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od1_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od1_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od1_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od1_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od1_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od1_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od1_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od1_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od1_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od1_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od1_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od1_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od1_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od1_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od1_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od1_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od1_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od1_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od1_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od1_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od1_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od1_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od1_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od1_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od1_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od1_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od1_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od1_155 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od1_156 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od1_157 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od1_158 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od1_159 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od1_160 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od1_161 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od1_162 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od1_163 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od1_164 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od1_165 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od1_166 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od1_167 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od1_168 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od1_169 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od1_170 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od1_171 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od1_172 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od1_173 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od1_174 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od1_175 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem b6r1_02bbabaa_od1_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r1_02bbabaa_pPos b6r1_02bbabaa_pNeg b6r1_02bbabaa_pPosCol b6r1_02bbabaa_pNegCol
      82930 82937 223440 223460 160000 1
      48 1
      2 1 b6r1_02bbabaa_od1_boxes = true :=
  b6r1_02bbabaa_od1_ok_s0 <|
  b6r1_02bbabaa_od1_ok_s1 <|
  b6r1_02bbabaa_od1_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
