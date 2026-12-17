/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9AAA05baCore

/-!
# Mixed Odd Chunk 4 for `[0.5165,0.517]x[1.361563,1.362344]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [4..4]` for `m9aaa_05ba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9aaa_05ba_od4_0 :
    m9aaa_05ba_odBoxOk 4
      ⟨40, 41, 8, 43, 12, 4, true⟩ = true := by
  decide +kernel
private theorem m9aaa_05ba_od4_1 :
    m9aaa_05ba_odBoxOk 4
      ⟨41, 42, 8, 43, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9aaa_05ba_od4_2 :
    m9aaa_05ba_odBoxOk 4
      ⟨42, 43, 8, 43, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9aaa_05ba_od4_3 :
    m9aaa_05ba_odBoxOk 4
      ⟨86, 87, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9aaa_05ba_od4_4 :
    m9aaa_05ba_odBoxOk 4
      ⟨87, 88, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9aaa_05ba_od4_5 :
    m9aaa_05ba_odBoxOk 4
      ⟨88, 89, 16, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_05ba_od4_6 :
    m9aaa_05ba_odBoxOk 4
      ⟨89, 90, 16, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_05ba_od4_7 :
    m9aaa_05ba_odBoxOk 4
      ⟨90, 91, 16, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_05ba_od4_8 :
    m9aaa_05ba_odBoxOk 4
      ⟨91, 92, 16, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_05ba_od4_9 :
    m9aaa_05ba_odBoxOk 4
      ⟨92, 93, 16, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_05ba_od4_10 :
    m9aaa_05ba_odBoxOk 4
      ⟨186, 187, 32, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_05ba_od4_11 :
    m9aaa_05ba_odBoxOk 4
      ⟨187, 188, 32, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_05ba_od4_12 :
    m9aaa_05ba_odBoxOk 4
      ⟨188, 189, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_05ba_od4_13 :
    m9aaa_05ba_odBoxOk 4
      ⟨189, 190, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_05ba_od4_14 :
    m9aaa_05ba_odBoxOk 4
      ⟨190, 191, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_05ba_od4_15 :
    m9aaa_05ba_odBoxOk 4
      ⟨191, 192, 32, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_05ba_od4_16 :
    m9aaa_05ba_odBoxOk 4
      ⟨384, 385, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_05ba_od4_17 :
    m9aaa_05ba_odBoxOk 4
      ⟨385, 386, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_05ba_od4_18 :
    m9aaa_05ba_odBoxOk 4
      ⟨386, 387, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_05ba_od4_19 :
    m9aaa_05ba_odBoxOk 4
      ⟨387, 388, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_05ba_od4_20 :
    m9aaa_05ba_odBoxOk 4
      ⟨776, 777, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_05ba_od4_21 :
    m9aaa_05ba_odBoxOk 4
      ⟨777, 778, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_05ba_od4_22 :
    m9aaa_05ba_odBoxOk 4
      ⟨778, 779, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_05ba_od4_23 :
    m9aaa_05ba_odBoxOk 4
      ⟨779, 780, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_05ba_od4_24 :
    m9aaa_05ba_odBoxOk 4
      ⟨1560, 1561, 256, 48, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_05ba_od4_25 :
    m9aaa_05ba_odBoxOk 4
      ⟨1561, 1562, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_05ba_od4_26 :
    m9aaa_05ba_odBoxOk 4
      ⟨1562, 1563, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_05ba_od4_27 :
    m9aaa_05ba_odBoxOk 4
      ⟨1563, 1564, 256, 48, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_05ba_od4_28 :
    m9aaa_05ba_odBoxOk 4
      ⟨1564, 1565, 256, 48, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_05ba_od4_29 :
    m9aaa_05ba_odBoxOk 4
      ⟨1565, 1566, 256, 48, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_05ba_od4_30 :
    m9aaa_05ba_odBoxOk 4
      ⟨1566, 1567, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_05ba_od4_31 :
    m9aaa_05ba_odBoxOk 4
      ⟨1567, 1569, 256, 42, 18, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_05ba_od4_32 :
    m9aaa_05ba_odBoxOk 4
      ⟨1569, 1571, 256, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_05ba_od4_33 :
    m9aaa_05ba_odBoxOk 4
      ⟨1571, 1573, 256, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_05ba_od4_34 :
    m9aaa_05ba_odBoxOk 4
      ⟨1573, 1575, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_05ba_od4_35 :
    m9aaa_05ba_odBoxOk 4
      ⟨1575, 1579, 256, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_05ba_od4_36 :
    m9aaa_05ba_odBoxOk 4
      ⟨1579, 1583, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_05ba_od4_37 :
    m9aaa_05ba_odBoxOk 4
      ⟨1583, 1587, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_05ba_od4_38 :
    m9aaa_05ba_odBoxOk 4
      ⟨1587, 1591, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_05ba_od4_39 :
    m9aaa_05ba_odBoxOk 4
      ⟨1591, 1595, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_05ba_od4_40 :
    m9aaa_05ba_odBoxOk 4
      ⟨1595, 1603, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_05ba_od4_41 :
    m9aaa_05ba_odBoxOk 4
      ⟨1603, 1611, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_05ba_od4_42 :
    m9aaa_05ba_odBoxOk 4
      ⟨1611, 1619, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_05ba_od4_43 :
    m9aaa_05ba_odBoxOk 4
      ⟨1619, 1627, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_05ba_od4_44 :
    m9aaa_05ba_odBoxOk 4
      ⟨1627, 1635, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_05ba_od4_45 :
    m9aaa_05ba_odBoxOk 4
      ⟨1635, 1643, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_05ba_od4_46 :
    m9aaa_05ba_odBoxOk 4
      ⟨1643, 1651, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_05ba_od4_47 :
    m9aaa_05ba_odBoxOk 4
      ⟨1651, 1667, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_05ba_od4_48 :
    m9aaa_05ba_odBoxOk 4
      ⟨1667, 1683, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_05ba_od4_49 :
    m9aaa_05ba_odBoxOk 4
      ⟨1683, 1699, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_05ba_od4_50 :
    m9aaa_05ba_odBoxOk 4
      ⟨1699, 1715, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_05ba_od4_51 :
    m9aaa_05ba_odBoxOk 4
      ⟨1715, 1731, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_05ba_od4_52 :
    m9aaa_05ba_odBoxOk 4
      ⟨1731, 1747, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_05ba_od4_53 :
    m9aaa_05ba_odBoxOk 4
      ⟨1747, 1763, 256, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_05ba_od4_54 :
    m9aaa_05ba_odBoxOk 4
      ⟨1763, 1779, 256, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_05ba_od4_55 :
    m9aaa_05ba_odBoxOk 4
      ⟨1779, 1795, 256, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_05ba_od4_56 :
    m9aaa_05ba_odBoxOk 4
      ⟨1795, 1811, 256, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_05ba_od4_57 :
    m9aaa_05ba_odBoxOk 4
      ⟨1811, 1827, 256, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_05ba_od4_58 :
    m9aaa_05ba_odBoxOk 4
      ⟨1827, 1843, 256, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_05ba_od4_59 :
    m9aaa_05ba_odBoxOk 4
      ⟨1843, 1859, 256, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_05ba_od4_60 :
    m9aaa_05ba_odBoxOk 4
      ⟨1859, 1875, 256, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_05ba_od4_61 :
    m9aaa_05ba_odBoxOk 4
      ⟨1875, 1891, 256, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_05ba_od4_62 :
    m9aaa_05ba_odBoxOk 4
      ⟨1891, 1923, 256, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_05ba_od4_63 :
    m9aaa_05ba_odBoxOk 4
      ⟨1923, 1955, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_05ba_od4_64 :
    m9aaa_05ba_odBoxOk 4
      ⟨1955, 1987, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_05ba_od4_65 :
    m9aaa_05ba_odBoxOk 4
      ⟨1987, 2019, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_05ba_od4_66 :
    m9aaa_05ba_odBoxOk 4
      ⟨2019, 2051, 256, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_05ba_od4_67 :
    m9aaa_05ba_odBoxOk 4
      ⟨2051, 2083, 256, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_05ba_od4_68 :
    m9aaa_05ba_odBoxOk 4
      ⟨2083, 2115, 256, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_05ba_od4_69 :
    m9aaa_05ba_odBoxOk 4
      ⟨2115, 2147, 256, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_05ba_od4_70 :
    m9aaa_05ba_odBoxOk 4
      ⟨2147, 2179, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_05ba_od4_71 :
    m9aaa_05ba_odBoxOk 4
      ⟨2179, 2211, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_05ba_od4_72 :
    m9aaa_05ba_odBoxOk 4
      ⟨2211, 2243, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_05ba_od4_73 :
    m9aaa_05ba_odBoxOk 4
      ⟨2243, 2275, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_05ba_od4_74 :
    m9aaa_05ba_odBoxOk 4
      ⟨2275, 2307, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_05ba_od4_75 :
    m9aaa_05ba_odBoxOk 4
      ⟨2307, 2339, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_05ba_od4_76 :
    m9aaa_05ba_odBoxOk 4
      ⟨2339, 2371, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_05ba_od4_77 :
    m9aaa_05ba_odBoxOk 4
      ⟨2371, 2403, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_05ba_od4_78 :
    m9aaa_05ba_odBoxOk 4
      ⟨2403, 2435, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_05ba_od4_79 :
    m9aaa_05ba_odBoxOk 4
      ⟨2435, 2467, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_05ba_od4_80 :
    m9aaa_05ba_odBoxOk 4
      ⟨2467, 2499, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_05ba_od4_81 :
    m9aaa_05ba_odBoxOk 4
      ⟨2499, 2531, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_05ba_od4_82 :
    m9aaa_05ba_odBoxOk 4
      ⟨2531, 2563, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_05ba_od4_83 :
    m9aaa_05ba_odBoxOk 4
      ⟨2563, 2595, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_05ba_od4_84 :
    m9aaa_05ba_odBoxOk 4
      ⟨2595, 2627, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_05ba_od4_85 :
    m9aaa_05ba_odBoxOk 4
      ⟨2627, 2659, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_05ba_od4_86 :
    m9aaa_05ba_odBoxOk 4
      ⟨2659, 2691, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_05ba_od4_87 :
    m9aaa_05ba_odBoxOk 4
      ⟨2691, 2723, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_05ba_od4_88 :
    m9aaa_05ba_odBoxOk 4
      ⟨2723, 2755, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_05ba_od4_89 :
    m9aaa_05ba_odBoxOk 4
      ⟨2755, 2787, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_05ba_od4_90 :
    m9aaa_05ba_odBoxOk 4
      ⟨2787, 2819, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_05ba_od4_91 :
    m9aaa_05ba_odBoxOk 4
      ⟨2819, 2851, 256, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_05ba_od4_92 :
    m9aaa_05ba_odBoxOk 4
      ⟨2851, 2883, 256, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_05ba_od4_93 :
    m9aaa_05ba_odBoxOk 4
      ⟨2883, 2915, 256, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_05ba_od4_94 :
    m9aaa_05ba_odBoxOk 4
      ⟨2915, 2947, 256, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_05ba_od4_95 :
    m9aaa_05ba_odBoxOk 4
      ⟨2947, 2979, 256, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_05ba_od4_96 :
    m9aaa_05ba_odBoxOk 4
      ⟨2979, 3011, 256, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_05ba_od4_97 :
    m9aaa_05ba_odBoxOk 4
      ⟨3011, 3043, 256, 37, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_05ba_od4_98 :
    m9aaa_05ba_odBoxOk 4
      ⟨3043, 3075, 256, 37, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_05ba_od4_99 :
    m9aaa_05ba_odBoxOk 4
      ⟨3075, 3107, 256, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_05ba_od4_100 :
    m9aaa_05ba_odBoxOk 4
      ⟨3107, 3139, 256, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_05ba_od4_101 :
    m9aaa_05ba_odBoxOk 4
      ⟨3139, 3171, 256, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_05ba_od4_102 :
    m9aaa_05ba_odBoxOk 4
      ⟨3171, 3203, 256, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_05ba_od4_103 :
    m9aaa_05ba_odBoxOk 4
      ⟨3203, 3235, 256, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_05ba_od4_104 :
    m9aaa_05ba_odBoxOk 4
      ⟨3235, 3299, 256, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_05ba_od4_105 :
    m9aaa_05ba_odBoxOk 4
      ⟨3299, 3363, 256, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_05ba_od4_106 :
    m9aaa_05ba_odBoxOk 4
      ⟨3363, 3427, 256, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_05ba_od4_107 :
    m9aaa_05ba_odBoxOk 4
      ⟨3427, 3491, 256, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_05ba_od4_108 :
    m9aaa_05ba_odBoxOk 4
      ⟨3491, 3555, 256, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_05ba_od4_109 :
    m9aaa_05ba_odBoxOk 4
      ⟨3555, 3619, 256, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_05ba_od4_110 :
    m9aaa_05ba_odBoxOk 4
      ⟨3619, 3683, 256, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_05ba_od4_111 :
    m9aaa_05ba_odBoxOk 4
      ⟨3683, 3747, 256, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_05ba_od4_112 :
    m9aaa_05ba_odBoxOk 4
      ⟨3747, 3811, 256, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_05ba_od4_113 :
    m9aaa_05ba_odBoxOk 4
      ⟨3811, 3875, 256, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_05ba_od4_114 :
    m9aaa_05ba_odBoxOk 4
      ⟨3875, 3939, 256, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_05ba_od4_115 :
    m9aaa_05ba_odBoxOk 4
      ⟨3939, 4003, 256, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_05ba_od4_116 :
    m9aaa_05ba_odBoxOk 4
      ⟨4003, 4067, 256, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_05ba_od4_117 :
    m9aaa_05ba_odBoxOk 4
      ⟨4067, 4131, 256, 33, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_05ba_od4_118 :
    m9aaa_05ba_odBoxOk 4
      ⟨4131, 4195, 256, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_05ba_od4_119 :
    m9aaa_05ba_odBoxOk 4
      ⟨4195, 4259, 256, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_05ba_od4_120 :
    m9aaa_05ba_odBoxOk 4
      ⟨4259, 4323, 256, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_05ba_od4_121 :
    m9aaa_05ba_odBoxOk 4
      ⟨4323, 4451, 256, 32, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_05ba_od4_122 :
    m9aaa_05ba_odBoxOk 4
      ⟨4451, 4579, 256, 31, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_05ba_od4_123 :
    m9aaa_05ba_odBoxOk 4
      ⟨4579, 4707, 256, 31, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_05ba_od4_124 :
    m9aaa_05ba_odBoxOk 4
      ⟨4707, 4835, 256, 30, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_05ba_od4_125 :
    m9aaa_05ba_odBoxOk 4
      ⟨4835, 4963, 256, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_05ba_od4_126 :
    m9aaa_05ba_odBoxOk 4
      ⟨4963, 5091, 256, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_05ba_od4_127 :
    m9aaa_05ba_odBoxOk 4
      ⟨5091, 5219, 256, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_05ba_od4_128 :
    m9aaa_05ba_odBoxOk 4
      ⟨5219, 5347, 256, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_05ba_od4_129 :
    m9aaa_05ba_odBoxOk 4
      ⟨5347, 5475, 256, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_05ba_od4_130 :
    m9aaa_05ba_odBoxOk 4
      ⟨5475, 5603, 256, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_05ba_od4_131 :
    m9aaa_05ba_odBoxOk 4
      ⟨5603, 5731, 256, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_05ba_od4_132 :
    m9aaa_05ba_odBoxOk 4
      ⟨5731, 5859, 256, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_05ba_od4_133 :
    m9aaa_05ba_odBoxOk 4
      ⟨5859, 5987, 256, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_05ba_od4_134 :
    m9aaa_05ba_odBoxOk 4
      ⟨5987, 6115, 256, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_05ba_od4_135 :
    m9aaa_05ba_odBoxOk 4
      ⟨6115, 6243, 256, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_05ba_od4_136 :
    m9aaa_05ba_odBoxOk 4
      ⟨6243, 6371, 256, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_05ba_od4_137 :
    m9aaa_05ba_odBoxOk 4
      ⟨6371, 6627, 256, 24, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_05ba_od4_138 :
    m9aaa_05ba_odBoxOk 4
      ⟨6627, 6883, 256, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_05ba_od4_139 :
    m9aaa_05ba_odBoxOk 4
      ⟨6883, 7139, 256, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_05ba_od4_140 :
    m9aaa_05ba_odBoxOk 4
      ⟨7139, 7395, 256, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_05ba_od4_141 :
    m9aaa_05ba_odBoxOk 4
      ⟨7395, 7651, 256, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_05ba_od4_142 :
    m9aaa_05ba_odBoxOk 4
      ⟨7651, 7907, 256, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_05ba_od4_143 :
    m9aaa_05ba_odBoxOk 4
      ⟨7907, 8163, 256, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_05ba_od4_144 :
    m9aaa_05ba_odBoxOk 4
      ⟨8163, 8419, 256, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_05ba_od4_145 :
    m9aaa_05ba_odBoxOk 4
      ⟨8419, 8675, 256, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_05ba_od4_146 :
    m9aaa_05ba_odBoxOk 4
      ⟨8675, 8931, 256, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_05ba_od4_147 :
    m9aaa_05ba_odBoxOk 4
      ⟨8931, 9187, 256, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_05ba_od4_148 :
    m9aaa_05ba_odBoxOk 4
      ⟨9187, 9443, 256, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_05ba_od4_149 :
    m9aaa_05ba_odBoxOk 4
      ⟨9443, 9699, 256, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_05ba_od4_150 :
    m9aaa_05ba_odBoxOk 4
      ⟨9699, 9955, 256, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_05ba_od4_151 :
    m9aaa_05ba_odBoxOk 4
      ⟨9955, 10211, 256, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_05ba_od4_152 :
    m9aaa_05ba_odBoxOk 4
      ⟨10211, 10467, 256, 9, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_05ba_od4_153 :
    m9aaa_05ba_odBoxOk 4
      ⟨10467, 10979, 256, 8, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_05ba_od4_154 :
    m9aaa_05ba_odBoxOk 4
      ⟨10979, 11491, 256, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_05ba_od4_155 :
    m9aaa_05ba_odBoxOk 4
      ⟨22982, 23779, 512, 4, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_05ba_od4_156 :
    m9aaa_05ba_odBoxOk 4
      ⟨23779, 24576, 512, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_05ba_od4_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9aaa_05ba_pPos m9aaa_05ba_pNeg m9aaa_05ba_pPosCol m9aaa_05ba_pNegCol
      16528 16544 43570 43595 32000 4
      48 1
      1859 256 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9aaa_05ba_pPos m9aaa_05ba_pNeg m9aaa_05ba_pPosCol m9aaa_05ba_pNegCol
      16528 16544 43570 43595 32000 4
      48 1
      5 1 (m9aaa_05ba_od4_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_05ba_od4_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_05ba_od4_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_05ba_od4_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_05ba_od4_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_05ba_od4_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_05ba_od4_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_05ba_od4_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_05ba_od4_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_05ba_od4_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_05ba_od4_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_05ba_od4_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_05ba_od4_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_05ba_od4_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_05ba_od4_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_05ba_od4_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_05ba_od4_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_05ba_od4_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_05ba_od4_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_05ba_od4_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_05ba_od4_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_05ba_od4_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_05ba_od4_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_05ba_od4_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_05ba_od4_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_05ba_od4_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_05ba_od4_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_05ba_od4_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_05ba_od4_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_05ba_od4_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_05ba_od4_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_05ba_od4_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_05ba_od4_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_05ba_od4_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_05ba_od4_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_05ba_od4_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_05ba_od4_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_05ba_od4_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_05ba_od4_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_05ba_od4_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_05ba_od4_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_05ba_od4_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_05ba_od4_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_05ba_od4_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_05ba_od4_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_05ba_od4_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_05ba_od4_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_05ba_od4_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_05ba_od4_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_05ba_od4_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_05ba_od4_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_05ba_od4_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_05ba_od4_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_05ba_od4_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_05ba_od4_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_05ba_od4_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_05ba_od4_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_05ba_od4_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_05ba_od4_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_05ba_od4_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_05ba_od4_59 <|
  hr
private theorem m9aaa_05ba_od4_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9aaa_05ba_pPos m9aaa_05ba_pNeg m9aaa_05ba_pPosCol m9aaa_05ba_pNegCol
      16528 16544 43570 43595 32000 4
      48 1
      4259 256 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9aaa_05ba_pPos m9aaa_05ba_pNeg m9aaa_05ba_pPosCol m9aaa_05ba_pNegCol
      16528 16544 43570 43595 32000 4
      48 1
      1859 256 (m9aaa_05ba_od4_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_05ba_od4_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_05ba_od4_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_05ba_od4_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_05ba_od4_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_05ba_od4_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_05ba_od4_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_05ba_od4_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_05ba_od4_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_05ba_od4_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_05ba_od4_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_05ba_od4_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_05ba_od4_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_05ba_od4_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_05ba_od4_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_05ba_od4_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_05ba_od4_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_05ba_od4_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_05ba_od4_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_05ba_od4_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_05ba_od4_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_05ba_od4_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_05ba_od4_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_05ba_od4_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_05ba_od4_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_05ba_od4_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_05ba_od4_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_05ba_od4_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_05ba_od4_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_05ba_od4_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_05ba_od4_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_05ba_od4_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_05ba_od4_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_05ba_od4_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_05ba_od4_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_05ba_od4_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_05ba_od4_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_05ba_od4_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_05ba_od4_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_05ba_od4_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_05ba_od4_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_05ba_od4_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_05ba_od4_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_05ba_od4_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_05ba_od4_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_05ba_od4_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_05ba_od4_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_05ba_od4_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_05ba_od4_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_05ba_od4_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_05ba_od4_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_05ba_od4_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_05ba_od4_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_05ba_od4_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_05ba_od4_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_05ba_od4_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_05ba_od4_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_05ba_od4_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_05ba_od4_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_05ba_od4_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_05ba_od4_119 <|
  hr
private theorem m9aaa_05ba_od4_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9aaa_05ba_pPos m9aaa_05ba_pNeg m9aaa_05ba_pPosCol m9aaa_05ba_pNegCol
      16528 16544 43570 43595 32000 4
      48 1
      4259 256 m9aaa_05ba_od4_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_05ba_od4_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_05ba_od4_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_05ba_od4_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_05ba_od4_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_05ba_od4_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_05ba_od4_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_05ba_od4_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_05ba_od4_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_05ba_od4_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_05ba_od4_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_05ba_od4_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_05ba_od4_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_05ba_od4_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_05ba_od4_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_05ba_od4_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_05ba_od4_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_05ba_od4_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_05ba_od4_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_05ba_od4_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_05ba_od4_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_05ba_od4_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_05ba_od4_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_05ba_od4_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_05ba_od4_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_05ba_od4_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_05ba_od4_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_05ba_od4_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_05ba_od4_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_05ba_od4_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_05ba_od4_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_05ba_od4_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_05ba_od4_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_05ba_od4_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_05ba_od4_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_05ba_od4_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_05ba_od4_155 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_05ba_od4_156 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m9aaa_05ba_od4_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9aaa_05ba_pPos m9aaa_05ba_pNeg m9aaa_05ba_pPosCol m9aaa_05ba_pNegCol
      16528 16544 43570 43595 32000 4
      48 1
      5 1 m9aaa_05ba_od4_boxes = true :=
  m9aaa_05ba_od4_ok_s0 <|
  m9aaa_05ba_od4_ok_s1 <|
  m9aaa_05ba_od4_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
