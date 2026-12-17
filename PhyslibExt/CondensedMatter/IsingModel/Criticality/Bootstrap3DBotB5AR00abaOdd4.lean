/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB5AR00abaCore

/-!
# Mixed Odd Chunk 4 for `[0.51805,0.5184]x[1.375,1.375354]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [4..4]` for `b5ar_00aba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b5ar_00aba_od4_0 :
    b5ar_00aba_odBoxOk 4
      ⟨40, 41, 8, 43, 11, 4, true⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od4_1 :
    b5ar_00aba_odBoxOk 4
      ⟨82, 83, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od4_2 :
    b5ar_00aba_odBoxOk 4
      ⟨83, 85, 16, 43, 13, 4, true⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od4_3 :
    b5ar_00aba_odBoxOk 4
      ⟨85, 86, 16, 43, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od4_4 :
    b5ar_00aba_odBoxOk 4
      ⟨86, 87, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od4_5 :
    b5ar_00aba_odBoxOk 4
      ⟨87, 88, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od4_6 :
    b5ar_00aba_odBoxOk 4
      ⟨88, 89, 16, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od4_7 :
    b5ar_00aba_odBoxOk 4
      ⟨89, 90, 16, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od4_8 :
    b5ar_00aba_odBoxOk 4
      ⟨90, 91, 16, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od4_9 :
    b5ar_00aba_odBoxOk 4
      ⟨91, 92, 16, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od4_10 :
    b5ar_00aba_odBoxOk 4
      ⟨92, 93, 16, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od4_11 :
    b5ar_00aba_odBoxOk 4
      ⟨186, 187, 32, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od4_12 :
    b5ar_00aba_odBoxOk 4
      ⟨187, 188, 32, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od4_13 :
    b5ar_00aba_odBoxOk 4
      ⟨188, 189, 32, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od4_14 :
    b5ar_00aba_odBoxOk 4
      ⟨189, 190, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od4_15 :
    b5ar_00aba_odBoxOk 4
      ⟨190, 191, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od4_16 :
    b5ar_00aba_odBoxOk 4
      ⟨191, 192, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od4_17 :
    b5ar_00aba_odBoxOk 4
      ⟨384, 385, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od4_18 :
    b5ar_00aba_odBoxOk 4
      ⟨385, 386, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od4_19 :
    b5ar_00aba_odBoxOk 4
      ⟨386, 387, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od4_20 :
    b5ar_00aba_odBoxOk 4
      ⟨387, 388, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od4_21 :
    b5ar_00aba_odBoxOk 4
      ⟨388, 389, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od4_22 :
    b5ar_00aba_odBoxOk 4
      ⟨389, 390, 64, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od4_23 :
    b5ar_00aba_odBoxOk 4
      ⟨780, 781, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od4_24 :
    b5ar_00aba_odBoxOk 4
      ⟨781, 782, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od4_25 :
    b5ar_00aba_odBoxOk 4
      ⟨782, 783, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od4_26 :
    b5ar_00aba_odBoxOk 4
      ⟨1566, 1567, 256, 48, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od4_27 :
    b5ar_00aba_odBoxOk 4
      ⟨1567, 1568, 256, 48, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od4_28 :
    b5ar_00aba_odBoxOk 4
      ⟨1568, 1569, 256, 48, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od4_29 :
    b5ar_00aba_odBoxOk 4
      ⟨3138, 3139, 512, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od4_30 :
    b5ar_00aba_odBoxOk 4
      ⟨3139, 3140, 512, 48, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od4_31 :
    b5ar_00aba_odBoxOk 4
      ⟨3140, 3141, 512, 48, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od4_32 :
    b5ar_00aba_odBoxOk 4
      ⟨3141, 3142, 512, 48, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od4_33 :
    b5ar_00aba_odBoxOk 4
      ⟨3142, 3143, 512, 48, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od4_34 :
    b5ar_00aba_odBoxOk 4
      ⟨3143, 3144, 512, 48, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od4_35 :
    b5ar_00aba_odBoxOk 4
      ⟨1572, 1573, 256, 48, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od4_36 :
    b5ar_00aba_odBoxOk 4
      ⟨1573, 1574, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od4_37 :
    b5ar_00aba_odBoxOk 4
      ⟨1574, 1575, 256, 48, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od4_38 :
    b5ar_00aba_odBoxOk 4
      ⟨1575, 1577, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od4_39 :
    b5ar_00aba_odBoxOk 4
      ⟨1577, 1579, 256, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od4_40 :
    b5ar_00aba_odBoxOk 4
      ⟨1579, 1581, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od4_41 :
    b5ar_00aba_odBoxOk 4
      ⟨1581, 1583, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od4_42 :
    b5ar_00aba_odBoxOk 4
      ⟨1583, 1587, 256, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od4_43 :
    b5ar_00aba_odBoxOk 4
      ⟨1587, 1591, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od4_44 :
    b5ar_00aba_odBoxOk 4
      ⟨1591, 1595, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od4_45 :
    b5ar_00aba_odBoxOk 4
      ⟨1595, 1599, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od4_46 :
    b5ar_00aba_odBoxOk 4
      ⟨1599, 1603, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od4_47 :
    b5ar_00aba_odBoxOk 4
      ⟨1603, 1611, 256, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od4_48 :
    b5ar_00aba_odBoxOk 4
      ⟨1611, 1619, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od4_49 :
    b5ar_00aba_odBoxOk 4
      ⟨1619, 1627, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od4_50 :
    b5ar_00aba_odBoxOk 4
      ⟨1627, 1635, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od4_51 :
    b5ar_00aba_odBoxOk 4
      ⟨1635, 1643, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od4_52 :
    b5ar_00aba_odBoxOk 4
      ⟨1643, 1651, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od4_53 :
    b5ar_00aba_odBoxOk 4
      ⟨1651, 1659, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od4_54 :
    b5ar_00aba_odBoxOk 4
      ⟨1659, 1667, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od4_55 :
    b5ar_00aba_odBoxOk 4
      ⟨1667, 1683, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od4_56 :
    b5ar_00aba_odBoxOk 4
      ⟨1683, 1699, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od4_57 :
    b5ar_00aba_odBoxOk 4
      ⟨1699, 1715, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od4_58 :
    b5ar_00aba_odBoxOk 4
      ⟨1715, 1731, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od4_59 :
    b5ar_00aba_odBoxOk 4
      ⟨1731, 1747, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od4_60 :
    b5ar_00aba_odBoxOk 4
      ⟨1747, 1763, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od4_61 :
    b5ar_00aba_odBoxOk 4
      ⟨1763, 1779, 256, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od4_62 :
    b5ar_00aba_odBoxOk 4
      ⟨1779, 1795, 256, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od4_63 :
    b5ar_00aba_odBoxOk 4
      ⟨1795, 1811, 256, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od4_64 :
    b5ar_00aba_odBoxOk 4
      ⟨1811, 1827, 256, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od4_65 :
    b5ar_00aba_odBoxOk 4
      ⟨1827, 1843, 256, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od4_66 :
    b5ar_00aba_odBoxOk 4
      ⟨1843, 1859, 256, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od4_67 :
    b5ar_00aba_odBoxOk 4
      ⟨1859, 1875, 256, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od4_68 :
    b5ar_00aba_odBoxOk 4
      ⟨1875, 1891, 256, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od4_69 :
    b5ar_00aba_odBoxOk 4
      ⟨1891, 1907, 256, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od4_70 :
    b5ar_00aba_odBoxOk 4
      ⟨1907, 1923, 256, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od4_71 :
    b5ar_00aba_odBoxOk 4
      ⟨1923, 1939, 256, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od4_72 :
    b5ar_00aba_odBoxOk 4
      ⟨1939, 1955, 256, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od4_73 :
    b5ar_00aba_odBoxOk 4
      ⟨1955, 1971, 256, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od4_74 :
    b5ar_00aba_odBoxOk 4
      ⟨1971, 1987, 256, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od4_75 :
    b5ar_00aba_odBoxOk 4
      ⟨1987, 2019, 256, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od4_76 :
    b5ar_00aba_odBoxOk 4
      ⟨2019, 2051, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od4_77 :
    b5ar_00aba_odBoxOk 4
      ⟨2051, 2083, 256, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od4_78 :
    b5ar_00aba_odBoxOk 4
      ⟨2083, 2115, 256, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od4_79 :
    b5ar_00aba_odBoxOk 4
      ⟨2115, 2147, 256, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od4_80 :
    b5ar_00aba_odBoxOk 4
      ⟨2147, 2179, 256, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od4_81 :
    b5ar_00aba_odBoxOk 4
      ⟨2179, 2211, 256, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od4_82 :
    b5ar_00aba_odBoxOk 4
      ⟨2211, 2243, 256, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od4_83 :
    b5ar_00aba_odBoxOk 4
      ⟨2243, 2275, 256, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od4_84 :
    b5ar_00aba_odBoxOk 4
      ⟨2275, 2307, 256, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od4_85 :
    b5ar_00aba_odBoxOk 4
      ⟨2307, 2339, 256, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od4_86 :
    b5ar_00aba_odBoxOk 4
      ⟨2339, 2371, 256, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od4_87 :
    b5ar_00aba_odBoxOk 4
      ⟨2371, 2403, 256, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od4_88 :
    b5ar_00aba_odBoxOk 4
      ⟨2403, 2435, 256, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od4_89 :
    b5ar_00aba_odBoxOk 4
      ⟨2435, 2467, 256, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od4_90 :
    b5ar_00aba_odBoxOk 4
      ⟨2467, 2499, 256, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od4_91 :
    b5ar_00aba_odBoxOk 4
      ⟨2499, 2531, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od4_92 :
    b5ar_00aba_odBoxOk 4
      ⟨2531, 2563, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od4_93 :
    b5ar_00aba_odBoxOk 4
      ⟨2563, 2595, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od4_94 :
    b5ar_00aba_odBoxOk 4
      ⟨2595, 2627, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od4_95 :
    b5ar_00aba_odBoxOk 4
      ⟨2627, 2659, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od4_96 :
    b5ar_00aba_odBoxOk 4
      ⟨2659, 2691, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od4_97 :
    b5ar_00aba_odBoxOk 4
      ⟨2691, 2723, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od4_98 :
    b5ar_00aba_odBoxOk 4
      ⟨2723, 2755, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od4_99 :
    b5ar_00aba_odBoxOk 4
      ⟨2755, 2787, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od4_100 :
    b5ar_00aba_odBoxOk 4
      ⟨2787, 2819, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od4_101 :
    b5ar_00aba_odBoxOk 4
      ⟨2819, 2851, 256, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od4_102 :
    b5ar_00aba_odBoxOk 4
      ⟨2851, 2883, 256, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od4_103 :
    b5ar_00aba_odBoxOk 4
      ⟨2883, 2915, 256, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od4_104 :
    b5ar_00aba_odBoxOk 4
      ⟨2915, 2947, 256, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od4_105 :
    b5ar_00aba_odBoxOk 4
      ⟨2947, 2979, 256, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od4_106 :
    b5ar_00aba_odBoxOk 4
      ⟨2979, 3011, 256, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od4_107 :
    b5ar_00aba_odBoxOk 4
      ⟨3011, 3043, 256, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od4_108 :
    b5ar_00aba_odBoxOk 4
      ⟨3043, 3075, 256, 37, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od4_109 :
    b5ar_00aba_odBoxOk 4
      ⟨3075, 3107, 256, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od4_110 :
    b5ar_00aba_odBoxOk 4
      ⟨3107, 3139, 256, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od4_111 :
    b5ar_00aba_odBoxOk 4
      ⟨3139, 3171, 256, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od4_112 :
    b5ar_00aba_odBoxOk 4
      ⟨3171, 3203, 256, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od4_113 :
    b5ar_00aba_odBoxOk 4
      ⟨3203, 3235, 256, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od4_114 :
    b5ar_00aba_odBoxOk 4
      ⟨3235, 3267, 256, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od4_115 :
    b5ar_00aba_odBoxOk 4
      ⟨3267, 3331, 256, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od4_116 :
    b5ar_00aba_odBoxOk 4
      ⟨3331, 3395, 256, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od4_117 :
    b5ar_00aba_odBoxOk 4
      ⟨3395, 3459, 256, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od4_118 :
    b5ar_00aba_odBoxOk 4
      ⟨3459, 3523, 256, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od4_119 :
    b5ar_00aba_odBoxOk 4
      ⟨3523, 3587, 256, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od4_120 :
    b5ar_00aba_odBoxOk 4
      ⟨3587, 3651, 256, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od4_121 :
    b5ar_00aba_odBoxOk 4
      ⟨3651, 3715, 256, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od4_122 :
    b5ar_00aba_odBoxOk 4
      ⟨3715, 3779, 256, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od4_123 :
    b5ar_00aba_odBoxOk 4
      ⟨3779, 3843, 256, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od4_124 :
    b5ar_00aba_odBoxOk 4
      ⟨3843, 3907, 256, 33, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od4_125 :
    b5ar_00aba_odBoxOk 4
      ⟨3907, 3971, 256, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od4_126 :
    b5ar_00aba_odBoxOk 4
      ⟨3971, 4035, 256, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od4_127 :
    b5ar_00aba_odBoxOk 4
      ⟨4035, 4099, 256, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od4_128 :
    b5ar_00aba_odBoxOk 4
      ⟨4099, 4163, 256, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od4_129 :
    b5ar_00aba_odBoxOk 4
      ⟨4163, 4227, 256, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od4_130 :
    b5ar_00aba_odBoxOk 4
      ⟨4227, 4291, 256, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od4_131 :
    b5ar_00aba_odBoxOk 4
      ⟨4291, 4355, 256, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od4_132 :
    b5ar_00aba_odBoxOk 4
      ⟨4355, 4419, 256, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od4_133 :
    b5ar_00aba_odBoxOk 4
      ⟨4419, 4547, 256, 31, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od4_134 :
    b5ar_00aba_odBoxOk 4
      ⟨4547, 4675, 256, 31, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od4_135 :
    b5ar_00aba_odBoxOk 4
      ⟨4675, 4803, 256, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od4_136 :
    b5ar_00aba_odBoxOk 4
      ⟨4803, 4931, 256, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od4_137 :
    b5ar_00aba_odBoxOk 4
      ⟨4931, 5059, 256, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od4_138 :
    b5ar_00aba_odBoxOk 4
      ⟨5059, 5187, 256, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od4_139 :
    b5ar_00aba_odBoxOk 4
      ⟨5187, 5315, 256, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od4_140 :
    b5ar_00aba_odBoxOk 4
      ⟨5315, 5443, 256, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od4_141 :
    b5ar_00aba_odBoxOk 4
      ⟨5443, 5571, 256, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od4_142 :
    b5ar_00aba_odBoxOk 4
      ⟨5571, 5699, 256, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od4_143 :
    b5ar_00aba_odBoxOk 4
      ⟨5699, 5827, 256, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od4_144 :
    b5ar_00aba_odBoxOk 4
      ⟨5827, 5955, 256, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od4_145 :
    b5ar_00aba_odBoxOk 4
      ⟨5955, 6083, 256, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od4_146 :
    b5ar_00aba_odBoxOk 4
      ⟨6083, 6211, 256, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od4_147 :
    b5ar_00aba_odBoxOk 4
      ⟨6211, 6339, 256, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od4_148 :
    b5ar_00aba_odBoxOk 4
      ⟨6339, 6467, 256, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od4_149 :
    b5ar_00aba_odBoxOk 4
      ⟨6467, 6595, 256, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od4_150 :
    b5ar_00aba_odBoxOk 4
      ⟨6595, 6851, 256, 23, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od4_151 :
    b5ar_00aba_odBoxOk 4
      ⟨6851, 7107, 256, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od4_152 :
    b5ar_00aba_odBoxOk 4
      ⟨7107, 7363, 256, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od4_153 :
    b5ar_00aba_odBoxOk 4
      ⟨7363, 7619, 256, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od4_154 :
    b5ar_00aba_odBoxOk 4
      ⟨7619, 7875, 256, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od4_155 :
    b5ar_00aba_odBoxOk 4
      ⟨7875, 8131, 256, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od4_156 :
    b5ar_00aba_odBoxOk 4
      ⟨8131, 8387, 256, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od4_157 :
    b5ar_00aba_odBoxOk 4
      ⟨8387, 8643, 256, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od4_158 :
    b5ar_00aba_odBoxOk 4
      ⟨8643, 8899, 256, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od4_159 :
    b5ar_00aba_odBoxOk 4
      ⟨8899, 9155, 256, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od4_160 :
    b5ar_00aba_odBoxOk 4
      ⟨9155, 9411, 256, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od4_161 :
    b5ar_00aba_odBoxOk 4
      ⟨9411, 9667, 256, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od4_162 :
    b5ar_00aba_odBoxOk 4
      ⟨9667, 9923, 256, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od4_163 :
    b5ar_00aba_odBoxOk 4
      ⟨9923, 10179, 256, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od4_164 :
    b5ar_00aba_odBoxOk 4
      ⟨10179, 10435, 256, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od4_165 :
    b5ar_00aba_odBoxOk 4
      ⟨10435, 10691, 256, 8, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od4_166 :
    b5ar_00aba_odBoxOk 4
      ⟨10691, 10947, 256, 7, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od4_167 :
    b5ar_00aba_odBoxOk 4
      ⟨10947, 11459, 256, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od4_168 :
    b5ar_00aba_odBoxOk 4
      ⟨22918, 23747, 512, 4, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od4_169 :
    b5ar_00aba_odBoxOk 4
      ⟨23747, 24576, 512, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od4_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5ar_00aba_pPos b5ar_00aba_pNeg b5ar_00aba_pPosCol b5ar_00aba_pNegCol
      124332 124416 330000 330085 240000 4
      48 1
      1747 256 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5ar_00aba_pPos b5ar_00aba_pNeg b5ar_00aba_pPosCol b5ar_00aba_pNegCol
      124332 124416 330000 330085 240000 4
      48 1
      5 1 (b5ar_00aba_od4_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aba_od4_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aba_od4_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aba_od4_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aba_od4_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aba_od4_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aba_od4_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aba_od4_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aba_od4_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aba_od4_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aba_od4_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aba_od4_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aba_od4_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aba_od4_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aba_od4_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aba_od4_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aba_od4_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aba_od4_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aba_od4_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aba_od4_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aba_od4_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aba_od4_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aba_od4_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aba_od4_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aba_od4_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aba_od4_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aba_od4_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aba_od4_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aba_od4_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aba_od4_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aba_od4_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aba_od4_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aba_od4_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aba_od4_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aba_od4_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aba_od4_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aba_od4_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aba_od4_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aba_od4_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aba_od4_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aba_od4_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aba_od4_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aba_od4_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aba_od4_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aba_od4_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aba_od4_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aba_od4_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aba_od4_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aba_od4_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aba_od4_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aba_od4_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aba_od4_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aba_od4_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aba_od4_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aba_od4_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aba_od4_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aba_od4_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aba_od4_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aba_od4_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aba_od4_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aba_od4_59 <|
  hr
private theorem b5ar_00aba_od4_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5ar_00aba_pPos b5ar_00aba_pNeg b5ar_00aba_pPosCol b5ar_00aba_pNegCol
      124332 124416 330000 330085 240000 4
      48 1
      3587 256 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5ar_00aba_pPos b5ar_00aba_pNeg b5ar_00aba_pPosCol b5ar_00aba_pNegCol
      124332 124416 330000 330085 240000 4
      48 1
      1747 256 (b5ar_00aba_od4_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aba_od4_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aba_od4_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aba_od4_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aba_od4_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aba_od4_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aba_od4_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aba_od4_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aba_od4_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aba_od4_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aba_od4_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aba_od4_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aba_od4_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aba_od4_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aba_od4_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aba_od4_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aba_od4_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aba_od4_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aba_od4_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aba_od4_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aba_od4_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aba_od4_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aba_od4_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aba_od4_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aba_od4_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aba_od4_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aba_od4_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aba_od4_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aba_od4_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aba_od4_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aba_od4_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aba_od4_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aba_od4_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aba_od4_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aba_od4_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aba_od4_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aba_od4_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aba_od4_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aba_od4_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aba_od4_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aba_od4_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aba_od4_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aba_od4_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aba_od4_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aba_od4_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aba_od4_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aba_od4_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aba_od4_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aba_od4_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aba_od4_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aba_od4_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aba_od4_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aba_od4_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aba_od4_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aba_od4_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aba_od4_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aba_od4_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aba_od4_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aba_od4_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aba_od4_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aba_od4_119 <|
  hr
private theorem b5ar_00aba_od4_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5ar_00aba_pPos b5ar_00aba_pNeg b5ar_00aba_pPosCol b5ar_00aba_pNegCol
      124332 124416 330000 330085 240000 4
      48 1
      3587 256 b5ar_00aba_od4_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aba_od4_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aba_od4_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aba_od4_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aba_od4_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aba_od4_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aba_od4_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aba_od4_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aba_od4_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aba_od4_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aba_od4_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aba_od4_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aba_od4_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aba_od4_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aba_od4_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aba_od4_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aba_od4_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aba_od4_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aba_od4_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aba_od4_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aba_od4_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aba_od4_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aba_od4_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aba_od4_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aba_od4_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aba_od4_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aba_od4_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aba_od4_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aba_od4_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aba_od4_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aba_od4_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aba_od4_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aba_od4_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aba_od4_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aba_od4_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aba_od4_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aba_od4_155 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aba_od4_156 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aba_od4_157 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aba_od4_158 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aba_od4_159 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aba_od4_160 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aba_od4_161 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aba_od4_162 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aba_od4_163 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aba_od4_164 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aba_od4_165 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aba_od4_166 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aba_od4_167 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aba_od4_168 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aba_od4_169 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem b5ar_00aba_od4_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5ar_00aba_pPos b5ar_00aba_pNeg b5ar_00aba_pPosCol b5ar_00aba_pNegCol
      124332 124416 330000 330085 240000 4
      48 1
      5 1 b5ar_00aba_od4_boxes = true :=
  b5ar_00aba_od4_ok_s0 <|
  b5ar_00aba_od4_ok_s1 <|
  b5ar_00aba_od4_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
