/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T08R01Core

/-!
# Mixed Odd Chunk 4 for `[0.516938,0.517]x[1.398375,1.3985]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [4..4]` for `m9t08r_01` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9t08r_01_od4_0 :
    m9t08r_01_odBoxOk 4
      ⟨80, 81, 16, 55, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od4_1 :
    m9t08r_01_odBoxOk 4
      ⟨81, 82, 16, 55, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od4_2 :
    m9t08r_01_odBoxOk 4
      ⟨82, 83, 16, 55, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od4_3 :
    m9t08r_01_odBoxOk 4
      ⟨83, 84, 16, 55, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od4_4 :
    m9t08r_01_odBoxOk 4
      ⟨84, 85, 16, 55, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od4_5 :
    m9t08r_01_odBoxOk 4
      ⟨85, 86, 16, 55, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od4_6 :
    m9t08r_01_odBoxOk 4
      ⟨86, 87, 16, 55, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od4_7 :
    m9t08r_01_odBoxOk 4
      ⟨87, 88, 16, 55, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od4_8 :
    m9t08r_01_odBoxOk 4
      ⟨176, 177, 32, 55, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od4_9 :
    m9t08r_01_odBoxOk 4
      ⟨177, 178, 32, 55, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od4_10 :
    m9t08r_01_odBoxOk 4
      ⟨178, 179, 32, 55, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od4_11 :
    m9t08r_01_odBoxOk 4
      ⟨179, 180, 32, 55, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od4_12 :
    m9t08r_01_odBoxOk 4
      ⟨180, 181, 32, 55, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od4_13 :
    m9t08r_01_odBoxOk 4
      ⟨181, 182, 32, 55, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od4_14 :
    m9t08r_01_odBoxOk 4
      ⟨182, 183, 32, 55, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od4_15 :
    m9t08r_01_odBoxOk 4
      ⟨183, 184, 32, 55, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od4_16 :
    m9t08r_01_odBoxOk 4
      ⟨184, 185, 32, 55, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od4_17 :
    m9t08r_01_odBoxOk 4
      ⟨185, 186, 32, 55, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od4_18 :
    m9t08r_01_odBoxOk 4
      ⟨186, 187, 32, 55, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od4_19 :
    m9t08r_01_odBoxOk 4
      ⟨187, 188, 32, 55, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od4_20 :
    m9t08r_01_odBoxOk 4
      ⟨188, 189, 32, 55, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od4_21 :
    m9t08r_01_odBoxOk 4
      ⟨189, 190, 32, 55, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od4_22 :
    m9t08r_01_odBoxOk 4
      ⟨190, 191, 32, 55, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od4_23 :
    m9t08r_01_odBoxOk 4
      ⟨382, 383, 64, 55, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od4_24 :
    m9t08r_01_odBoxOk 4
      ⟨383, 384, 64, 55, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od4_25 :
    m9t08r_01_odBoxOk 4
      ⟨384, 385, 64, 54, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od4_26 :
    m9t08r_01_odBoxOk 4
      ⟨385, 386, 64, 54, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od4_27 :
    m9t08r_01_odBoxOk 4
      ⟨386, 387, 64, 54, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od4_28 :
    m9t08r_01_odBoxOk 4
      ⟨387, 388, 64, 54, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od4_29 :
    m9t08r_01_odBoxOk 4
      ⟨776, 777, 128, 54, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od4_30 :
    m9t08r_01_odBoxOk 4
      ⟨777, 778, 128, 54, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od4_31 :
    m9t08r_01_odBoxOk 4
      ⟨778, 779, 128, 54, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od4_32 :
    m9t08r_01_odBoxOk 4
      ⟨779, 780, 128, 54, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od4_33 :
    m9t08r_01_odBoxOk 4
      ⟨780, 781, 128, 54, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od4_34 :
    m9t08r_01_odBoxOk 4
      ⟨1562, 1563, 256, 60, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od4_35 :
    m9t08r_01_odBoxOk 4
      ⟨1563, 1564, 256, 60, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od4_36 :
    m9t08r_01_odBoxOk 4
      ⟨1564, 1565, 256, 60, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od4_37 :
    m9t08r_01_odBoxOk 4
      ⟨1565, 1566, 256, 60, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od4_38 :
    m9t08r_01_odBoxOk 4
      ⟨1566, 1567, 256, 60, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od4_39 :
    m9t08r_01_odBoxOk 4
      ⟨1567, 1568, 256, 60, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od4_40 :
    m9t08r_01_odBoxOk 4
      ⟨1568, 1569, 256, 60, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od4_41 :
    m9t08r_01_odBoxOk 4
      ⟨1569, 1571, 256, 54, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od4_42 :
    m9t08r_01_odBoxOk 4
      ⟨1571, 1573, 256, 54, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od4_43 :
    m9t08r_01_odBoxOk 4
      ⟨1573, 1575, 256, 54, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od4_44 :
    m9t08r_01_odBoxOk 4
      ⟨1575, 1577, 256, 54, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od4_45 :
    m9t08r_01_odBoxOk 4
      ⟨1577, 1581, 256, 54, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od4_46 :
    m9t08r_01_odBoxOk 4
      ⟨1581, 1585, 256, 54, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od4_47 :
    m9t08r_01_odBoxOk 4
      ⟨1585, 1589, 256, 54, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od4_48 :
    m9t08r_01_odBoxOk 4
      ⟨1589, 1593, 256, 54, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od4_49 :
    m9t08r_01_odBoxOk 4
      ⟨1593, 1597, 256, 54, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od4_50 :
    m9t08r_01_odBoxOk 4
      ⟨1597, 1605, 256, 54, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od4_51 :
    m9t08r_01_odBoxOk 4
      ⟨1605, 1613, 256, 54, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od4_52 :
    m9t08r_01_odBoxOk 4
      ⟨1613, 1621, 256, 54, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od4_53 :
    m9t08r_01_odBoxOk 4
      ⟨1621, 1629, 256, 54, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od4_54 :
    m9t08r_01_odBoxOk 4
      ⟨1629, 1637, 256, 54, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od4_55 :
    m9t08r_01_odBoxOk 4
      ⟨1637, 1645, 256, 54, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od4_56 :
    m9t08r_01_odBoxOk 4
      ⟨1645, 1653, 256, 54, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od4_57 :
    m9t08r_01_odBoxOk 4
      ⟨1653, 1661, 256, 54, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od4_58 :
    m9t08r_01_odBoxOk 4
      ⟨1661, 1677, 256, 54, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od4_59 :
    m9t08r_01_odBoxOk 4
      ⟨1677, 1693, 256, 54, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od4_60 :
    m9t08r_01_odBoxOk 4
      ⟨1693, 1709, 256, 54, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od4_61 :
    m9t08r_01_odBoxOk 4
      ⟨1709, 1725, 256, 54, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od4_62 :
    m9t08r_01_odBoxOk 4
      ⟨1725, 1741, 256, 54, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od4_63 :
    m9t08r_01_odBoxOk 4
      ⟨1741, 1757, 256, 54, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od4_64 :
    m9t08r_01_odBoxOk 4
      ⟨1757, 1773, 256, 54, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od4_65 :
    m9t08r_01_odBoxOk 4
      ⟨1773, 1789, 256, 54, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od4_66 :
    m9t08r_01_odBoxOk 4
      ⟨1789, 1805, 256, 54, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od4_67 :
    m9t08r_01_odBoxOk 4
      ⟨1805, 1821, 256, 53, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od4_68 :
    m9t08r_01_odBoxOk 4
      ⟨1821, 1837, 256, 53, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od4_69 :
    m9t08r_01_odBoxOk 4
      ⟨1837, 1853, 256, 53, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od4_70 :
    m9t08r_01_odBoxOk 4
      ⟨1853, 1869, 256, 53, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od4_71 :
    m9t08r_01_odBoxOk 4
      ⟨1869, 1885, 256, 53, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od4_72 :
    m9t08r_01_odBoxOk 4
      ⟨1885, 1901, 256, 53, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od4_73 :
    m9t08r_01_odBoxOk 4
      ⟨1901, 1933, 256, 53, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od4_74 :
    m9t08r_01_odBoxOk 4
      ⟨1933, 1965, 256, 53, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od4_75 :
    m9t08r_01_odBoxOk 4
      ⟨1965, 1997, 256, 53, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od4_76 :
    m9t08r_01_odBoxOk 4
      ⟨1997, 2029, 256, 53, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od4_77 :
    m9t08r_01_odBoxOk 4
      ⟨2029, 2061, 256, 53, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od4_78 :
    m9t08r_01_odBoxOk 4
      ⟨2061, 2093, 256, 52, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od4_79 :
    m9t08r_01_odBoxOk 4
      ⟨2093, 2125, 256, 52, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od4_80 :
    m9t08r_01_odBoxOk 4
      ⟨2125, 2157, 256, 52, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od4_81 :
    m9t08r_01_odBoxOk 4
      ⟨2157, 2189, 256, 52, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od4_82 :
    m9t08r_01_odBoxOk 4
      ⟨2189, 2221, 256, 52, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od4_83 :
    m9t08r_01_odBoxOk 4
      ⟨2221, 2253, 256, 52, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od4_84 :
    m9t08r_01_odBoxOk 4
      ⟨2253, 2269, 256, 52, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od4_85 :
    m9t08r_01_odBoxOk 4
      ⟨2269, 2285, 256, 52, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od4_86 :
    m9t08r_01_odBoxOk 4
      ⟨2285, 2301, 256, 52, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od4_87 :
    m9t08r_01_odBoxOk 4
      ⟨2301, 2317, 256, 52, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od4_88 :
    m9t08r_01_odBoxOk 4
      ⟨2317, 2333, 256, 51, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od4_89 :
    m9t08r_01_odBoxOk 4
      ⟨2333, 2349, 256, 51, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od4_90 :
    m9t08r_01_odBoxOk 4
      ⟨2349, 2365, 256, 51, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od4_91 :
    m9t08r_01_odBoxOk 4
      ⟨2365, 2381, 256, 51, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od4_92 :
    m9t08r_01_odBoxOk 4
      ⟨2381, 2397, 256, 51, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od4_93 :
    m9t08r_01_odBoxOk 4
      ⟨2397, 2413, 256, 51, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od4_94 :
    m9t08r_01_odBoxOk 4
      ⟨2413, 2429, 256, 51, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od4_95 :
    m9t08r_01_odBoxOk 4
      ⟨2429, 2445, 256, 51, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od4_96 :
    m9t08r_01_odBoxOk 4
      ⟨2445, 2461, 256, 51, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od4_97 :
    m9t08r_01_odBoxOk 4
      ⟨2461, 2477, 256, 51, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od4_98 :
    m9t08r_01_odBoxOk 4
      ⟨2477, 2493, 256, 51, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od4_99 :
    m9t08r_01_odBoxOk 4
      ⟨2493, 2509, 256, 51, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od4_100 :
    m9t08r_01_odBoxOk 4
      ⟨2509, 2517, 256, 51, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od4_101 :
    m9t08r_01_odBoxOk 4
      ⟨2517, 2525, 256, 51, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od4_102 :
    m9t08r_01_odBoxOk 4
      ⟨2525, 2533, 256, 51, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od4_103 :
    m9t08r_01_odBoxOk 4
      ⟨2533, 2541, 256, 51, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od4_104 :
    m9t08r_01_odBoxOk 4
      ⟨2541, 2549, 256, 51, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od4_105 :
    m9t08r_01_odBoxOk 4
      ⟨2549, 2557, 256, 51, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od4_106 :
    m9t08r_01_odBoxOk 4
      ⟨2557, 2565, 256, 51, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od4_107 :
    m9t08r_01_odBoxOk 4
      ⟨2565, 2573, 256, 50, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od4_108 :
    m9t08r_01_odBoxOk 4
      ⟨2573, 2581, 256, 50, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od4_109 :
    m9t08r_01_odBoxOk 4
      ⟨2581, 2589, 256, 50, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od4_110 :
    m9t08r_01_odBoxOk 4
      ⟨2589, 2597, 256, 50, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od4_111 :
    m9t08r_01_odBoxOk 4
      ⟨2597, 2605, 256, 50, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od4_112 :
    m9t08r_01_odBoxOk 4
      ⟨2605, 2609, 256, 50, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od4_113 :
    m9t08r_01_odBoxOk 4
      ⟨2609, 2613, 256, 50, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od4_114 :
    m9t08r_01_odBoxOk 4
      ⟨2613, 2617, 256, 50, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od4_115 :
    m9t08r_01_odBoxOk 4
      ⟨2617, 2621, 256, 50, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od4_116 :
    m9t08r_01_odBoxOk 4
      ⟨2621, 2625, 256, 50, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od4_117 :
    m9t08r_01_odBoxOk 4
      ⟨2625, 2633, 256, 50, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od4_118 :
    m9t08r_01_odBoxOk 4
      ⟨2633, 2641, 256, 50, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od4_119 :
    m9t08r_01_odBoxOk 4
      ⟨2641, 2649, 256, 50, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od4_120 :
    m9t08r_01_odBoxOk 4
      ⟨2649, 2657, 256, 50, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od4_121 :
    m9t08r_01_odBoxOk 4
      ⟨2657, 2665, 256, 50, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od4_122 :
    m9t08r_01_odBoxOk 4
      ⟨2665, 2673, 256, 50, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od4_123 :
    m9t08r_01_odBoxOk 4
      ⟨2673, 2681, 256, 50, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od4_124 :
    m9t08r_01_odBoxOk 4
      ⟨2681, 2689, 256, 50, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od4_125 :
    m9t08r_01_odBoxOk 4
      ⟨2689, 2697, 256, 50, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od4_126 :
    m9t08r_01_odBoxOk 4
      ⟨2697, 2705, 256, 50, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od4_127 :
    m9t08r_01_odBoxOk 4
      ⟨2705, 2721, 256, 50, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od4_128 :
    m9t08r_01_odBoxOk 4
      ⟨2721, 2737, 256, 50, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od4_129 :
    m9t08r_01_odBoxOk 4
      ⟨2737, 2753, 256, 50, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od4_130 :
    m9t08r_01_odBoxOk 4
      ⟨2753, 2769, 256, 50, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od4_131 :
    m9t08r_01_odBoxOk 4
      ⟨2769, 2785, 256, 50, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od4_132 :
    m9t08r_01_odBoxOk 4
      ⟨2785, 2801, 256, 50, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od4_133 :
    m9t08r_01_odBoxOk 4
      ⟨2801, 2817, 256, 50, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od4_134 :
    m9t08r_01_odBoxOk 4
      ⟨2817, 2833, 256, 49, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od4_135 :
    m9t08r_01_odBoxOk 4
      ⟨2833, 2849, 256, 49, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od4_136 :
    m9t08r_01_odBoxOk 4
      ⟨2849, 2865, 256, 49, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od4_137 :
    m9t08r_01_odBoxOk 4
      ⟨2865, 2897, 256, 49, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od4_138 :
    m9t08r_01_odBoxOk 4
      ⟨2897, 2929, 256, 49, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od4_139 :
    m9t08r_01_odBoxOk 4
      ⟨2929, 2961, 256, 49, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od4_140 :
    m9t08r_01_odBoxOk 4
      ⟨2961, 2993, 256, 49, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od4_141 :
    m9t08r_01_odBoxOk 4
      ⟨2993, 3025, 256, 49, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od4_142 :
    m9t08r_01_odBoxOk 4
      ⟨3025, 3057, 256, 49, 9, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od4_143 :
    m9t08r_01_odBoxOk 4
      ⟨3057, 3089, 256, 49, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od4_144 :
    m9t08r_01_odBoxOk 4
      ⟨3089, 3121, 256, 48, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od4_145 :
    m9t08r_01_odBoxOk 4
      ⟨3121, 3153, 256, 48, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od4_146 :
    m9t08r_01_odBoxOk 4
      ⟨3153, 3185, 256, 48, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od4_147 :
    m9t08r_01_odBoxOk 4
      ⟨3185, 3217, 256, 48, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od4_148 :
    m9t08r_01_odBoxOk 4
      ⟨3217, 3249, 256, 48, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od4_149 :
    m9t08r_01_odBoxOk 4
      ⟨3249, 3313, 256, 48, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od4_150 :
    m9t08r_01_odBoxOk 4
      ⟨3313, 3377, 256, 48, 9, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od4_151 :
    m9t08r_01_odBoxOk 4
      ⟨3377, 3441, 256, 47, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od4_152 :
    m9t08r_01_odBoxOk 4
      ⟨3441, 3505, 256, 47, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od4_153 :
    m9t08r_01_odBoxOk 4
      ⟨3505, 3569, 256, 47, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od4_154 :
    m9t08r_01_odBoxOk 4
      ⟨3569, 3633, 256, 47, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od4_155 :
    m9t08r_01_odBoxOk 4
      ⟨3633, 3697, 256, 46, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od4_156 :
    m9t08r_01_odBoxOk 4
      ⟨3697, 3761, 256, 46, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od4_157 :
    m9t08r_01_odBoxOk 4
      ⟨3761, 3825, 256, 46, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od4_158 :
    m9t08r_01_odBoxOk 4
      ⟨3825, 3889, 256, 46, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od4_159 :
    m9t08r_01_odBoxOk 4
      ⟨3889, 3953, 256, 45, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od4_160 :
    m9t08r_01_odBoxOk 4
      ⟨3953, 4017, 256, 45, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od4_161 :
    m9t08r_01_odBoxOk 4
      ⟨4017, 4081, 256, 45, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od4_162 :
    m9t08r_01_odBoxOk 4
      ⟨4081, 4145, 256, 45, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od4_163 :
    m9t08r_01_odBoxOk 4
      ⟨4145, 4273, 256, 44, 9, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od4_164 :
    m9t08r_01_odBoxOk 4
      ⟨4273, 4401, 256, 44, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od4_165 :
    m9t08r_01_odBoxOk 4
      ⟨4401, 4529, 256, 43, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od4_166 :
    m9t08r_01_odBoxOk 4
      ⟨4529, 4657, 256, 43, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od4_167 :
    m9t08r_01_odBoxOk 4
      ⟨4657, 4785, 256, 42, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od4_168 :
    m9t08r_01_odBoxOk 4
      ⟨4785, 4913, 256, 42, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od4_169 :
    m9t08r_01_odBoxOk 4
      ⟨4913, 5041, 256, 41, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od4_170 :
    m9t08r_01_odBoxOk 4
      ⟨5041, 5169, 256, 41, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od4_171 :
    m9t08r_01_odBoxOk 4
      ⟨5169, 5297, 256, 40, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od4_172 :
    m9t08r_01_odBoxOk 4
      ⟨5297, 5425, 256, 40, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od4_173 :
    m9t08r_01_odBoxOk 4
      ⟨5425, 5553, 256, 39, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od4_174 :
    m9t08r_01_odBoxOk 4
      ⟨5553, 5681, 256, 39, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od4_175 :
    m9t08r_01_odBoxOk 4
      ⟨5681, 5809, 256, 38, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od4_176 :
    m9t08r_01_odBoxOk 4
      ⟨5809, 5937, 256, 38, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od4_177 :
    m9t08r_01_odBoxOk 4
      ⟨5937, 6065, 256, 37, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od4_178 :
    m9t08r_01_odBoxOk 4
      ⟨6065, 6193, 256, 37, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od4_179 :
    m9t08r_01_odBoxOk 4
      ⟨6193, 6449, 256, 36, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od4_180 :
    m9t08r_01_odBoxOk 4
      ⟨6449, 6705, 256, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od4_181 :
    m9t08r_01_odBoxOk 4
      ⟨6705, 6961, 256, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od4_182 :
    m9t08r_01_odBoxOk 4
      ⟨6961, 7217, 256, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od4_183 :
    m9t08r_01_odBoxOk 4
      ⟨7217, 7473, 256, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od4_184 :
    m9t08r_01_odBoxOk 4
      ⟨7473, 7729, 256, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od4_185 :
    m9t08r_01_odBoxOk 4
      ⟨7729, 7985, 256, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od4_186 :
    m9t08r_01_odBoxOk 4
      ⟨7985, 8241, 256, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od4_187 :
    m9t08r_01_odBoxOk 4
      ⟨8241, 8497, 256, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od4_188 :
    m9t08r_01_odBoxOk 4
      ⟨8497, 8753, 256, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od4_189 :
    m9t08r_01_odBoxOk 4
      ⟨8753, 9009, 256, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od4_190 :
    m9t08r_01_odBoxOk 4
      ⟨9009, 9265, 256, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od4_191 :
    m9t08r_01_odBoxOk 4
      ⟨9265, 9521, 256, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od4_192 :
    m9t08r_01_odBoxOk 4
      ⟨9521, 9777, 256, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od4_193 :
    m9t08r_01_odBoxOk 4
      ⟨9777, 10033, 256, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od4_194 :
    m9t08r_01_odBoxOk 4
      ⟨10033, 10289, 256, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od4_195 :
    m9t08r_01_odBoxOk 4
      ⟨10289, 10545, 256, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od4_196 :
    m9t08r_01_odBoxOk 4
      ⟨10545, 10801, 256, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od4_197 :
    m9t08r_01_odBoxOk 4
      ⟨10801, 11313, 256, 18, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od4_198 :
    m9t08r_01_odBoxOk 4
      ⟨11313, 11825, 256, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od4_199 :
    m9t08r_01_odBoxOk 4
      ⟨11825, 12337, 256, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od4_200 :
    m9t08r_01_odBoxOk 4
      ⟨12337, 12849, 256, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od4_201 :
    m9t08r_01_odBoxOk 4
      ⟨12849, 13361, 256, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od4_202 :
    m9t08r_01_odBoxOk 4
      ⟨13361, 13873, 256, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od4_203 :
    m9t08r_01_odBoxOk 4
      ⟨13873, 14385, 256, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od4_204 :
    m9t08r_01_odBoxOk 4
      ⟨28770, 29745, 512, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od4_205 :
    m9t08r_01_odBoxOk 4
      ⟨29745, 30720, 512, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_01_od4_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08r_01_pPos m9t08r_01_pNeg m9t08r_01_pPosCol m9t08r_01_pNegCol
      8271 8272 22374 22376 16000 4
      60 1
      1693 256 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08r_01_pPos m9t08r_01_pNeg m9t08r_01_pPosCol m9t08r_01_pNegCol
      8271 8272 22374 22376 16000 4
      60 1
      5 1 (m9t08r_01_od4_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od4_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od4_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od4_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od4_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od4_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od4_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od4_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od4_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od4_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od4_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od4_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od4_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od4_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od4_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od4_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od4_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od4_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od4_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od4_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od4_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od4_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od4_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od4_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od4_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od4_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od4_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od4_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od4_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od4_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od4_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od4_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od4_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od4_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od4_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od4_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od4_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od4_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od4_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od4_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od4_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od4_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od4_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od4_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od4_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od4_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od4_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od4_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od4_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od4_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od4_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od4_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od4_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od4_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od4_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od4_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od4_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od4_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od4_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od4_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od4_59 <|
  hr
private theorem m9t08r_01_od4_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08r_01_pPos m9t08r_01_pNeg m9t08r_01_pPosCol m9t08r_01_pNegCol
      8271 8272 22374 22376 16000 4
      60 1
      2649 256 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08r_01_pPos m9t08r_01_pNeg m9t08r_01_pPosCol m9t08r_01_pNegCol
      8271 8272 22374 22376 16000 4
      60 1
      1693 256 (m9t08r_01_od4_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od4_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od4_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od4_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od4_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od4_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od4_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od4_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od4_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od4_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od4_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od4_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od4_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od4_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od4_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od4_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od4_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od4_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od4_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od4_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od4_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od4_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od4_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od4_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od4_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od4_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od4_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od4_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od4_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od4_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od4_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od4_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od4_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od4_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od4_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od4_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od4_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od4_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od4_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od4_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od4_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od4_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od4_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od4_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od4_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od4_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od4_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od4_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od4_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od4_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od4_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od4_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od4_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od4_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od4_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od4_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od4_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od4_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od4_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od4_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od4_119 <|
  hr
private theorem m9t08r_01_od4_ok_s2 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08r_01_pPos m9t08r_01_pNeg m9t08r_01_pPosCol m9t08r_01_pNegCol
      8271 8272 22374 22376 16000 4
      60 1
      6449 256 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08r_01_pPos m9t08r_01_pNeg m9t08r_01_pPosCol m9t08r_01_pNegCol
      8271 8272 22374 22376 16000 4
      60 1
      2649 256 (m9t08r_01_od4_boxes_c2 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od4_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od4_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od4_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od4_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od4_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od4_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od4_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od4_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od4_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od4_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od4_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od4_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od4_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od4_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od4_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od4_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od4_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od4_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od4_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od4_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od4_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od4_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od4_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od4_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od4_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od4_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od4_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od4_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od4_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od4_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od4_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od4_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od4_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od4_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od4_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od4_155 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od4_156 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od4_157 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od4_158 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od4_159 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od4_160 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od4_161 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od4_162 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od4_163 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od4_164 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od4_165 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od4_166 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od4_167 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od4_168 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od4_169 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od4_170 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od4_171 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od4_172 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od4_173 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od4_174 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od4_175 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od4_176 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od4_177 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od4_178 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od4_179 <|
  hr
private theorem m9t08r_01_od4_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08r_01_pPos m9t08r_01_pNeg m9t08r_01_pPosCol m9t08r_01_pNegCol
      8271 8272 22374 22376 16000 4
      60 1
      6449 256 m9t08r_01_od4_boxes_c3 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od4_180 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od4_181 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od4_182 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od4_183 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od4_184 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od4_185 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od4_186 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od4_187 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od4_188 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od4_189 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od4_190 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od4_191 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od4_192 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od4_193 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od4_194 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od4_195 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od4_196 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od4_197 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od4_198 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od4_199 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od4_200 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od4_201 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od4_202 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od4_203 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od4_204 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_01_od4_205 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m9t08r_01_od4_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08r_01_pPos m9t08r_01_pNeg m9t08r_01_pPosCol m9t08r_01_pNegCol
      8271 8272 22374 22376 16000 4
      60 1
      5 1 m9t08r_01_od4_boxes = true :=
  m9t08r_01_od4_ok_s0 <|
  m9t08r_01_od4_ok_s1 <|
  m9t08r_01_od4_ok_s2 <|
  m9t08r_01_od4_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
