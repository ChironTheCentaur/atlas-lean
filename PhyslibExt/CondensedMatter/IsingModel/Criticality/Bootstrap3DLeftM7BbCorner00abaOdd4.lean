/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7BbCorner00abaCore

/-!
# Mixed Odd Chunk 4 for `[0.51425,0.515]x[1.35375,1.354688]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [4..4]` for `m7bbco_00aba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m7bbco_00aba_od4_0 :
    m7bbco_00aba_odBoxOk 4
      ⟨40, 41, 8, 43, 11, 4, true⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od4_1 :
    m7bbco_00aba_odBoxOk 4
      ⟨41, 42, 8, 43, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od4_2 :
    m7bbco_00aba_odBoxOk 4
      ⟨42, 43, 8, 43, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od4_3 :
    m7bbco_00aba_odBoxOk 4
      ⟨43, 44, 8, 43, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od4_4 :
    m7bbco_00aba_odBoxOk 4
      ⟨88, 89, 16, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od4_5 :
    m7bbco_00aba_odBoxOk 4
      ⟨89, 90, 16, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od4_6 :
    m7bbco_00aba_odBoxOk 4
      ⟨90, 91, 16, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od4_7 :
    m7bbco_00aba_odBoxOk 4
      ⟨91, 92, 16, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od4_8 :
    m7bbco_00aba_odBoxOk 4
      ⟨92, 93, 16, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od4_9 :
    m7bbco_00aba_odBoxOk 4
      ⟨186, 187, 32, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od4_10 :
    m7bbco_00aba_odBoxOk 4
      ⟨187, 188, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od4_11 :
    m7bbco_00aba_odBoxOk 4
      ⟨188, 189, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od4_12 :
    m7bbco_00aba_odBoxOk 4
      ⟨189, 190, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od4_13 :
    m7bbco_00aba_odBoxOk 4
      ⟨190, 191, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od4_14 :
    m7bbco_00aba_odBoxOk 4
      ⟨191, 192, 32, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od4_15 :
    m7bbco_00aba_odBoxOk 4
      ⟨384, 385, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od4_16 :
    m7bbco_00aba_odBoxOk 4
      ⟨385, 386, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od4_17 :
    m7bbco_00aba_odBoxOk 4
      ⟨386, 387, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od4_18 :
    m7bbco_00aba_odBoxOk 4
      ⟨387, 388, 64, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od4_19 :
    m7bbco_00aba_odBoxOk 4
      ⟨776, 777, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od4_20 :
    m7bbco_00aba_odBoxOk 4
      ⟨777, 778, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od4_21 :
    m7bbco_00aba_odBoxOk 4
      ⟨1556, 1557, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od4_22 :
    m7bbco_00aba_odBoxOk 4
      ⟨1557, 1558, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od4_23 :
    m7bbco_00aba_odBoxOk 4
      ⟨1558, 1559, 256, 48, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od4_24 :
    m7bbco_00aba_odBoxOk 4
      ⟨1559, 1560, 256, 48, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od4_25 :
    m7bbco_00aba_odBoxOk 4
      ⟨1560, 1561, 256, 48, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od4_26 :
    m7bbco_00aba_odBoxOk 4
      ⟨1561, 1563, 256, 42, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od4_27 :
    m7bbco_00aba_odBoxOk 4
      ⟨1563, 1565, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od4_28 :
    m7bbco_00aba_odBoxOk 4
      ⟨1565, 1567, 256, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od4_29 :
    m7bbco_00aba_odBoxOk 4
      ⟨1567, 1571, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od4_30 :
    m7bbco_00aba_odBoxOk 4
      ⟨1571, 1575, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od4_31 :
    m7bbco_00aba_odBoxOk 4
      ⟨1575, 1579, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od4_32 :
    m7bbco_00aba_odBoxOk 4
      ⟨1579, 1583, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od4_33 :
    m7bbco_00aba_odBoxOk 4
      ⟨1583, 1591, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od4_34 :
    m7bbco_00aba_odBoxOk 4
      ⟨1591, 1599, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od4_35 :
    m7bbco_00aba_odBoxOk 4
      ⟨1599, 1607, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od4_36 :
    m7bbco_00aba_odBoxOk 4
      ⟨1607, 1615, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od4_37 :
    m7bbco_00aba_odBoxOk 4
      ⟨1615, 1623, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od4_38 :
    m7bbco_00aba_odBoxOk 4
      ⟨1623, 1639, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od4_39 :
    m7bbco_00aba_odBoxOk 4
      ⟨1639, 1655, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od4_40 :
    m7bbco_00aba_odBoxOk 4
      ⟨1655, 1671, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od4_41 :
    m7bbco_00aba_odBoxOk 4
      ⟨1671, 1687, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od4_42 :
    m7bbco_00aba_odBoxOk 4
      ⟨1687, 1703, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od4_43 :
    m7bbco_00aba_odBoxOk 4
      ⟨1703, 1719, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od4_44 :
    m7bbco_00aba_odBoxOk 4
      ⟨1719, 1735, 256, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od4_45 :
    m7bbco_00aba_odBoxOk 4
      ⟨1735, 1751, 256, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od4_46 :
    m7bbco_00aba_odBoxOk 4
      ⟨1751, 1783, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od4_47 :
    m7bbco_00aba_odBoxOk 4
      ⟨1783, 1815, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od4_48 :
    m7bbco_00aba_odBoxOk 4
      ⟨1815, 1847, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od4_49 :
    m7bbco_00aba_odBoxOk 4
      ⟨1847, 1879, 256, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od4_50 :
    m7bbco_00aba_odBoxOk 4
      ⟨1879, 1911, 256, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od4_51 :
    m7bbco_00aba_odBoxOk 4
      ⟨1911, 1943, 256, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od4_52 :
    m7bbco_00aba_odBoxOk 4
      ⟨1943, 1975, 256, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od4_53 :
    m7bbco_00aba_odBoxOk 4
      ⟨1975, 2007, 256, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od4_54 :
    m7bbco_00aba_odBoxOk 4
      ⟨2007, 2039, 256, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od4_55 :
    m7bbco_00aba_odBoxOk 4
      ⟨2039, 2071, 256, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od4_56 :
    m7bbco_00aba_odBoxOk 4
      ⟨2071, 2103, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od4_57 :
    m7bbco_00aba_odBoxOk 4
      ⟨2103, 2135, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od4_58 :
    m7bbco_00aba_odBoxOk 4
      ⟨2135, 2167, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od4_59 :
    m7bbco_00aba_odBoxOk 4
      ⟨2167, 2199, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od4_60 :
    m7bbco_00aba_odBoxOk 4
      ⟨2199, 2231, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od4_61 :
    m7bbco_00aba_odBoxOk 4
      ⟨2231, 2263, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od4_62 :
    m7bbco_00aba_odBoxOk 4
      ⟨2263, 2295, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od4_63 :
    m7bbco_00aba_odBoxOk 4
      ⟨2295, 2327, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od4_64 :
    m7bbco_00aba_odBoxOk 4
      ⟨2327, 2359, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od4_65 :
    m7bbco_00aba_odBoxOk 4
      ⟨2359, 2391, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od4_66 :
    m7bbco_00aba_odBoxOk 4
      ⟨2391, 2423, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od4_67 :
    m7bbco_00aba_odBoxOk 4
      ⟨2423, 2455, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od4_68 :
    m7bbco_00aba_odBoxOk 4
      ⟨2455, 2487, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od4_69 :
    m7bbco_00aba_odBoxOk 4
      ⟨2487, 2519, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od4_70 :
    m7bbco_00aba_odBoxOk 4
      ⟨2519, 2551, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od4_71 :
    m7bbco_00aba_odBoxOk 4
      ⟨2551, 2583, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od4_72 :
    m7bbco_00aba_odBoxOk 4
      ⟨2583, 2615, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od4_73 :
    m7bbco_00aba_odBoxOk 4
      ⟨2615, 2647, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od4_74 :
    m7bbco_00aba_odBoxOk 4
      ⟨2647, 2679, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od4_75 :
    m7bbco_00aba_odBoxOk 4
      ⟨2679, 2711, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od4_76 :
    m7bbco_00aba_odBoxOk 4
      ⟨2711, 2743, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od4_77 :
    m7bbco_00aba_odBoxOk 4
      ⟨2743, 2775, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od4_78 :
    m7bbco_00aba_odBoxOk 4
      ⟨2775, 2807, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od4_79 :
    m7bbco_00aba_odBoxOk 4
      ⟨2807, 2839, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od4_80 :
    m7bbco_00aba_odBoxOk 4
      ⟨2839, 2871, 256, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od4_81 :
    m7bbco_00aba_odBoxOk 4
      ⟨2871, 2903, 256, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od4_82 :
    m7bbco_00aba_odBoxOk 4
      ⟨2903, 2935, 256, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od4_83 :
    m7bbco_00aba_odBoxOk 4
      ⟨2935, 2967, 256, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od4_84 :
    m7bbco_00aba_odBoxOk 4
      ⟨2967, 3031, 256, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od4_85 :
    m7bbco_00aba_odBoxOk 4
      ⟨3031, 3095, 256, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od4_86 :
    m7bbco_00aba_odBoxOk 4
      ⟨3095, 3159, 256, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od4_87 :
    m7bbco_00aba_odBoxOk 4
      ⟨3159, 3223, 256, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od4_88 :
    m7bbco_00aba_odBoxOk 4
      ⟨3223, 3287, 256, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od4_89 :
    m7bbco_00aba_odBoxOk 4
      ⟨3287, 3351, 256, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od4_90 :
    m7bbco_00aba_odBoxOk 4
      ⟨3351, 3415, 256, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od4_91 :
    m7bbco_00aba_odBoxOk 4
      ⟨3415, 3479, 256, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od4_92 :
    m7bbco_00aba_odBoxOk 4
      ⟨3479, 3543, 256, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od4_93 :
    m7bbco_00aba_odBoxOk 4
      ⟨3543, 3607, 256, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od4_94 :
    m7bbco_00aba_odBoxOk 4
      ⟨3607, 3671, 256, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od4_95 :
    m7bbco_00aba_odBoxOk 4
      ⟨3671, 3799, 256, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od4_96 :
    m7bbco_00aba_odBoxOk 4
      ⟨3799, 3927, 256, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od4_97 :
    m7bbco_00aba_odBoxOk 4
      ⟨3927, 4055, 256, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od4_98 :
    m7bbco_00aba_odBoxOk 4
      ⟨4055, 4183, 256, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od4_99 :
    m7bbco_00aba_odBoxOk 4
      ⟨4183, 4311, 256, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od4_100 :
    m7bbco_00aba_odBoxOk 4
      ⟨4311, 4439, 256, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od4_101 :
    m7bbco_00aba_odBoxOk 4
      ⟨4439, 4567, 256, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od4_102 :
    m7bbco_00aba_odBoxOk 4
      ⟨4567, 4695, 256, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od4_103 :
    m7bbco_00aba_odBoxOk 4
      ⟨4695, 4823, 256, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od4_104 :
    m7bbco_00aba_odBoxOk 4
      ⟨4823, 4951, 256, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od4_105 :
    m7bbco_00aba_odBoxOk 4
      ⟨4951, 5207, 256, 29, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od4_106 :
    m7bbco_00aba_odBoxOk 4
      ⟨5207, 5463, 256, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od4_107 :
    m7bbco_00aba_odBoxOk 4
      ⟨5463, 5719, 256, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od4_108 :
    m7bbco_00aba_odBoxOk 4
      ⟨5719, 5975, 256, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od4_109 :
    m7bbco_00aba_odBoxOk 4
      ⟨5975, 6231, 256, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od4_110 :
    m7bbco_00aba_odBoxOk 4
      ⟨6231, 6487, 256, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od4_111 :
    m7bbco_00aba_odBoxOk 4
      ⟨6487, 6743, 256, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od4_112 :
    m7bbco_00aba_odBoxOk 4
      ⟨6743, 6999, 256, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od4_113 :
    m7bbco_00aba_odBoxOk 4
      ⟨6999, 7255, 256, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od4_114 :
    m7bbco_00aba_odBoxOk 4
      ⟨7255, 7511, 256, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od4_115 :
    m7bbco_00aba_odBoxOk 4
      ⟨7511, 8023, 256, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od4_116 :
    m7bbco_00aba_odBoxOk 4
      ⟨8023, 8535, 256, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od4_117 :
    m7bbco_00aba_odBoxOk 4
      ⟨8535, 9047, 256, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od4_118 :
    m7bbco_00aba_odBoxOk 4
      ⟨9047, 9559, 256, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od4_119 :
    m7bbco_00aba_odBoxOk 4
      ⟨9559, 10071, 256, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od4_120 :
    m7bbco_00aba_odBoxOk 4
      ⟨10071, 10583, 256, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od4_121 :
    m7bbco_00aba_odBoxOk 4
      ⟨10583, 11095, 256, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od4_122 :
    m7bbco_00aba_odBoxOk 4
      ⟨11095, 11607, 256, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od4_123 :
    m7bbco_00aba_odBoxOk 4
      ⟨11607, 12288, 256, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od4_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bbco_00aba_pPos m7bbco_00aba_pNeg m7bbco_00aba_pPosCol m7bbco_00aba_pNegCol
      8228 8240 21660 21675 16000 4
      48 1
      2199 256 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bbco_00aba_pPos m7bbco_00aba_pNeg m7bbco_00aba_pPosCol m7bbco_00aba_pNegCol
      8228 8240 21660 21675 16000 4
      48 1
      5 1 (m7bbco_00aba_od4_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od4_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od4_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od4_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od4_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od4_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od4_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od4_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od4_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od4_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od4_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od4_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od4_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od4_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od4_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od4_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od4_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od4_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od4_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od4_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od4_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od4_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od4_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od4_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od4_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od4_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od4_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od4_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od4_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od4_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od4_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od4_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od4_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od4_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od4_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od4_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od4_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od4_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od4_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od4_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od4_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od4_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od4_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od4_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od4_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od4_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od4_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od4_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od4_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od4_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od4_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od4_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od4_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od4_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od4_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od4_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od4_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od4_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od4_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od4_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od4_59 <|
  hr
private theorem m7bbco_00aba_od4_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bbco_00aba_pPos m7bbco_00aba_pNeg m7bbco_00aba_pPosCol m7bbco_00aba_pNegCol
      8228 8240 21660 21675 16000 4
      48 1
      10071 256 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bbco_00aba_pPos m7bbco_00aba_pNeg m7bbco_00aba_pPosCol m7bbco_00aba_pNegCol
      8228 8240 21660 21675 16000 4
      48 1
      2199 256 (m7bbco_00aba_od4_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od4_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od4_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od4_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od4_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od4_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od4_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od4_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od4_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od4_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od4_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od4_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od4_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od4_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od4_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od4_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od4_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od4_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od4_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od4_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od4_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od4_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od4_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od4_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od4_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od4_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od4_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od4_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od4_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od4_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od4_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od4_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od4_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od4_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od4_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od4_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od4_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od4_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od4_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od4_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od4_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od4_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od4_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od4_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od4_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od4_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od4_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od4_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od4_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od4_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od4_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od4_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od4_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od4_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od4_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od4_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od4_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od4_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od4_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od4_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od4_119 <|
  hr
private theorem m7bbco_00aba_od4_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bbco_00aba_pPos m7bbco_00aba_pNeg m7bbco_00aba_pPosCol m7bbco_00aba_pNegCol
      8228 8240 21660 21675 16000 4
      48 1
      10071 256 m7bbco_00aba_od4_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od4_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od4_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od4_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od4_123 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m7bbco_00aba_od4_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bbco_00aba_pPos m7bbco_00aba_pNeg m7bbco_00aba_pPosCol m7bbco_00aba_pNegCol
      8228 8240 21660 21675 16000 4
      48 1
      5 1 m7bbco_00aba_od4_boxes = true :=
  m7bbco_00aba_od4_ok_s0 <|
  m7bbco_00aba_od4_ok_s1 <|
  m7bbco_00aba_od4_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
