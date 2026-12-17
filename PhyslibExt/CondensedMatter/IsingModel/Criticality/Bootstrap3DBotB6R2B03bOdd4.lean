/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R2B03bCore

/-!
# Mixed Odd Chunk 4 for `[0.518225,0.5184]x[1.398,1.3985]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [4..4]` for `b6r2b_03b` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b6r2b_03b_od4_0 :
    b6r2b_03b_odBoxOk 4
      ⟨80, 81, 16, 43, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od4_1 :
    b6r2b_03b_odBoxOk 4
      ⟨81, 82, 16, 43, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od4_2 :
    b6r2b_03b_odBoxOk 4
      ⟨82, 83, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od4_3 :
    b6r2b_03b_odBoxOk 4
      ⟨83, 85, 16, 43, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od4_4 :
    b6r2b_03b_odBoxOk 4
      ⟨85, 87, 16, 43, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od4_5 :
    b6r2b_03b_odBoxOk 4
      ⟨87, 88, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od4_6 :
    b6r2b_03b_odBoxOk 4
      ⟨88, 89, 16, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od4_7 :
    b6r2b_03b_odBoxOk 4
      ⟨89, 90, 16, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od4_8 :
    b6r2b_03b_odBoxOk 4
      ⟨90, 91, 16, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od4_9 :
    b6r2b_03b_odBoxOk 4
      ⟨91, 92, 16, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od4_10 :
    b6r2b_03b_odBoxOk 4
      ⟨92, 93, 16, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od4_11 :
    b6r2b_03b_odBoxOk 4
      ⟨93, 94, 16, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od4_12 :
    b6r2b_03b_odBoxOk 4
      ⟨188, 189, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od4_13 :
    b6r2b_03b_odBoxOk 4
      ⟨189, 190, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od4_14 :
    b6r2b_03b_odBoxOk 4
      ⟨190, 191, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od4_15 :
    b6r2b_03b_odBoxOk 4
      ⟨191, 192, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od4_16 :
    b6r2b_03b_odBoxOk 4
      ⟨192, 193, 32, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od4_17 :
    b6r2b_03b_odBoxOk 4
      ⟨386, 387, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od4_18 :
    b6r2b_03b_odBoxOk 4
      ⟨387, 388, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od4_19 :
    b6r2b_03b_odBoxOk 4
      ⟨388, 389, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od4_20 :
    b6r2b_03b_odBoxOk 4
      ⟨389, 390, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od4_21 :
    b6r2b_03b_odBoxOk 4
      ⟨390, 391, 64, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od4_22 :
    b6r2b_03b_odBoxOk 4
      ⟨782, 783, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od4_23 :
    b6r2b_03b_odBoxOk 4
      ⟨783, 784, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od4_24 :
    b6r2b_03b_odBoxOk 4
      ⟨1568, 1569, 256, 48, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od4_25 :
    b6r2b_03b_odBoxOk 4
      ⟨1569, 1570, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od4_26 :
    b6r2b_03b_odBoxOk 4
      ⟨1570, 1571, 256, 48, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od4_27 :
    b6r2b_03b_odBoxOk 4
      ⟨3142, 3143, 512, 48, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od4_28 :
    b6r2b_03b_odBoxOk 4
      ⟨3143, 3144, 512, 48, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od4_29 :
    b6r2b_03b_odBoxOk 4
      ⟨3144, 3145, 512, 48, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od4_30 :
    b6r2b_03b_odBoxOk 4
      ⟨3145, 3146, 512, 48, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od4_31 :
    b6r2b_03b_odBoxOk 4
      ⟨1573, 1574, 256, 48, 19, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od4_32 :
    b6r2b_03b_odBoxOk 4
      ⟨1574, 1575, 256, 48, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od4_33 :
    b6r2b_03b_odBoxOk 4
      ⟨1575, 1577, 256, 42, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od4_34 :
    b6r2b_03b_odBoxOk 4
      ⟨1577, 1579, 256, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od4_35 :
    b6r2b_03b_odBoxOk 4
      ⟨1579, 1581, 256, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od4_36 :
    b6r2b_03b_odBoxOk 4
      ⟨1581, 1585, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od4_37 :
    b6r2b_03b_odBoxOk 4
      ⟨1585, 1589, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od4_38 :
    b6r2b_03b_odBoxOk 4
      ⟨1589, 1593, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od4_39 :
    b6r2b_03b_odBoxOk 4
      ⟨1593, 1597, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od4_40 :
    b6r2b_03b_odBoxOk 4
      ⟨1597, 1605, 256, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od4_41 :
    b6r2b_03b_odBoxOk 4
      ⟨1605, 1613, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od4_42 :
    b6r2b_03b_odBoxOk 4
      ⟨1613, 1621, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od4_43 :
    b6r2b_03b_odBoxOk 4
      ⟨1621, 1629, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od4_44 :
    b6r2b_03b_odBoxOk 4
      ⟨1629, 1637, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od4_45 :
    b6r2b_03b_odBoxOk 4
      ⟨1637, 1653, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od4_46 :
    b6r2b_03b_odBoxOk 4
      ⟨1653, 1669, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od4_47 :
    b6r2b_03b_odBoxOk 4
      ⟨1669, 1685, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od4_48 :
    b6r2b_03b_odBoxOk 4
      ⟨1685, 1701, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od4_49 :
    b6r2b_03b_odBoxOk 4
      ⟨1701, 1717, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od4_50 :
    b6r2b_03b_odBoxOk 4
      ⟨1717, 1733, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od4_51 :
    b6r2b_03b_odBoxOk 4
      ⟨1733, 1749, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od4_52 :
    b6r2b_03b_odBoxOk 4
      ⟨1749, 1765, 256, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od4_53 :
    b6r2b_03b_odBoxOk 4
      ⟨1765, 1797, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od4_54 :
    b6r2b_03b_odBoxOk 4
      ⟨1797, 1829, 256, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od4_55 :
    b6r2b_03b_odBoxOk 4
      ⟨1829, 1861, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od4_56 :
    b6r2b_03b_odBoxOk 4
      ⟨1861, 1893, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od4_57 :
    b6r2b_03b_odBoxOk 4
      ⟨1893, 1925, 256, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od4_58 :
    b6r2b_03b_odBoxOk 4
      ⟨1925, 1957, 256, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od4_59 :
    b6r2b_03b_odBoxOk 4
      ⟨1957, 1989, 256, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od4_60 :
    b6r2b_03b_odBoxOk 4
      ⟨1989, 2021, 256, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od4_61 :
    b6r2b_03b_odBoxOk 4
      ⟨2021, 2053, 256, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od4_62 :
    b6r2b_03b_odBoxOk 4
      ⟨2053, 2085, 256, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od4_63 :
    b6r2b_03b_odBoxOk 4
      ⟨2085, 2117, 256, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od4_64 :
    b6r2b_03b_odBoxOk 4
      ⟨2117, 2149, 256, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od4_65 :
    b6r2b_03b_odBoxOk 4
      ⟨2149, 2181, 256, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od4_66 :
    b6r2b_03b_odBoxOk 4
      ⟨2181, 2213, 256, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od4_67 :
    b6r2b_03b_odBoxOk 4
      ⟨2213, 2245, 256, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od4_68 :
    b6r2b_03b_odBoxOk 4
      ⟨2245, 2277, 256, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od4_69 :
    b6r2b_03b_odBoxOk 4
      ⟨2277, 2309, 256, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od4_70 :
    b6r2b_03b_odBoxOk 4
      ⟨2309, 2341, 256, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od4_71 :
    b6r2b_03b_odBoxOk 4
      ⟨2341, 2373, 256, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od4_72 :
    b6r2b_03b_odBoxOk 4
      ⟨2373, 2405, 256, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od4_73 :
    b6r2b_03b_odBoxOk 4
      ⟨2405, 2437, 256, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od4_74 :
    b6r2b_03b_odBoxOk 4
      ⟨2437, 2469, 256, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od4_75 :
    b6r2b_03b_odBoxOk 4
      ⟨2469, 2501, 256, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od4_76 :
    b6r2b_03b_odBoxOk 4
      ⟨2501, 2533, 256, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od4_77 :
    b6r2b_03b_odBoxOk 4
      ⟨2533, 2549, 256, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od4_78 :
    b6r2b_03b_odBoxOk 4
      ⟨2549, 2565, 256, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od4_79 :
    b6r2b_03b_odBoxOk 4
      ⟨2565, 2581, 256, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od4_80 :
    b6r2b_03b_odBoxOk 4
      ⟨2581, 2597, 256, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od4_81 :
    b6r2b_03b_odBoxOk 4
      ⟨2597, 2613, 256, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od4_82 :
    b6r2b_03b_odBoxOk 4
      ⟨2613, 2629, 256, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od4_83 :
    b6r2b_03b_odBoxOk 4
      ⟨2629, 2645, 256, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od4_84 :
    b6r2b_03b_odBoxOk 4
      ⟨2645, 2661, 256, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od4_85 :
    b6r2b_03b_odBoxOk 4
      ⟨2661, 2677, 256, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od4_86 :
    b6r2b_03b_odBoxOk 4
      ⟨2677, 2693, 256, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od4_87 :
    b6r2b_03b_odBoxOk 4
      ⟨2693, 2709, 256, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od4_88 :
    b6r2b_03b_odBoxOk 4
      ⟨2709, 2725, 256, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od4_89 :
    b6r2b_03b_odBoxOk 4
      ⟨2725, 2741, 256, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od4_90 :
    b6r2b_03b_odBoxOk 4
      ⟨2741, 2757, 256, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od4_91 :
    b6r2b_03b_odBoxOk 4
      ⟨2757, 2773, 256, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od4_92 :
    b6r2b_03b_odBoxOk 4
      ⟨2773, 2789, 256, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od4_93 :
    b6r2b_03b_odBoxOk 4
      ⟨2789, 2805, 256, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od4_94 :
    b6r2b_03b_odBoxOk 4
      ⟨2805, 2821, 256, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od4_95 :
    b6r2b_03b_odBoxOk 4
      ⟨2821, 2837, 256, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od4_96 :
    b6r2b_03b_odBoxOk 4
      ⟨2837, 2853, 256, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od4_97 :
    b6r2b_03b_odBoxOk 4
      ⟨2853, 2869, 256, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od4_98 :
    b6r2b_03b_odBoxOk 4
      ⟨2869, 2901, 256, 37, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od4_99 :
    b6r2b_03b_odBoxOk 4
      ⟨2901, 2933, 256, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od4_100 :
    b6r2b_03b_odBoxOk 4
      ⟨2933, 2965, 256, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od4_101 :
    b6r2b_03b_odBoxOk 4
      ⟨2965, 2997, 256, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od4_102 :
    b6r2b_03b_odBoxOk 4
      ⟨2997, 3029, 256, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od4_103 :
    b6r2b_03b_odBoxOk 4
      ⟨3029, 3061, 256, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od4_104 :
    b6r2b_03b_odBoxOk 4
      ⟨3061, 3093, 256, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od4_105 :
    b6r2b_03b_odBoxOk 4
      ⟨3093, 3125, 256, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od4_106 :
    b6r2b_03b_odBoxOk 4
      ⟨3125, 3157, 256, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od4_107 :
    b6r2b_03b_odBoxOk 4
      ⟨3157, 3221, 256, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od4_108 :
    b6r2b_03b_odBoxOk 4
      ⟨3221, 3285, 256, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od4_109 :
    b6r2b_03b_odBoxOk 4
      ⟨3285, 3349, 256, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od4_110 :
    b6r2b_03b_odBoxOk 4
      ⟨3349, 3413, 256, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od4_111 :
    b6r2b_03b_odBoxOk 4
      ⟨3413, 3477, 256, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od4_112 :
    b6r2b_03b_odBoxOk 4
      ⟨3477, 3541, 256, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od4_113 :
    b6r2b_03b_odBoxOk 4
      ⟨3541, 3605, 256, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od4_114 :
    b6r2b_03b_odBoxOk 4
      ⟨3605, 3669, 256, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od4_115 :
    b6r2b_03b_odBoxOk 4
      ⟨3669, 3733, 256, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od4_116 :
    b6r2b_03b_odBoxOk 4
      ⟨3733, 3861, 256, 34, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od4_117 :
    b6r2b_03b_odBoxOk 4
      ⟨3861, 3989, 256, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od4_118 :
    b6r2b_03b_odBoxOk 4
      ⟨3989, 4117, 256, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od4_119 :
    b6r2b_03b_odBoxOk 4
      ⟨4117, 4245, 256, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od4_120 :
    b6r2b_03b_odBoxOk 4
      ⟨4245, 4373, 256, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od4_121 :
    b6r2b_03b_odBoxOk 4
      ⟨4373, 4501, 256, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od4_122 :
    b6r2b_03b_odBoxOk 4
      ⟨4501, 4629, 256, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od4_123 :
    b6r2b_03b_odBoxOk 4
      ⟨4629, 4757, 256, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od4_124 :
    b6r2b_03b_odBoxOk 4
      ⟨4757, 4885, 256, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od4_125 :
    b6r2b_03b_odBoxOk 4
      ⟨4885, 5013, 256, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od4_126 :
    b6r2b_03b_odBoxOk 4
      ⟨5013, 5269, 256, 29, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od4_127 :
    b6r2b_03b_odBoxOk 4
      ⟨5269, 5525, 256, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od4_128 :
    b6r2b_03b_odBoxOk 4
      ⟨5525, 5781, 256, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od4_129 :
    b6r2b_03b_odBoxOk 4
      ⟨5781, 6037, 256, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od4_130 :
    b6r2b_03b_odBoxOk 4
      ⟨6037, 6293, 256, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od4_131 :
    b6r2b_03b_odBoxOk 4
      ⟨6293, 6549, 256, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od4_132 :
    b6r2b_03b_odBoxOk 4
      ⟨6549, 6805, 256, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od4_133 :
    b6r2b_03b_odBoxOk 4
      ⟨6805, 7061, 256, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od4_134 :
    b6r2b_03b_odBoxOk 4
      ⟨7061, 7317, 256, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od4_135 :
    b6r2b_03b_odBoxOk 4
      ⟨7317, 7573, 256, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od4_136 :
    b6r2b_03b_odBoxOk 4
      ⟨7573, 8085, 256, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od4_137 :
    b6r2b_03b_odBoxOk 4
      ⟨8085, 8597, 256, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od4_138 :
    b6r2b_03b_odBoxOk 4
      ⟨8597, 9109, 256, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od4_139 :
    b6r2b_03b_odBoxOk 4
      ⟨9109, 9621, 256, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od4_140 :
    b6r2b_03b_odBoxOk 4
      ⟨9621, 10133, 256, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od4_141 :
    b6r2b_03b_odBoxOk 4
      ⟨10133, 10645, 256, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od4_142 :
    b6r2b_03b_odBoxOk 4
      ⟨10645, 11157, 256, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od4_143 :
    b6r2b_03b_odBoxOk 4
      ⟨11157, 11669, 256, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od4_144 :
    b6r2b_03b_odBoxOk 4
      ⟨11669, 12288, 256, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od4_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r2b_03b_pPos b6r2b_03b_pNeg b6r2b_03b_pPosCol b6r2b_03b_pNegCol
      20729 20736 55920 55940 40000 4
      48 1
      1989 256 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r2b_03b_pPos b6r2b_03b_pNeg b6r2b_03b_pPosCol b6r2b_03b_pNegCol
      20729 20736 55920 55940 40000 4
      48 1
      5 1 (b6r2b_03b_od4_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od4_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od4_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od4_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od4_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od4_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od4_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od4_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od4_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od4_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od4_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od4_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od4_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od4_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od4_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od4_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od4_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od4_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od4_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od4_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od4_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od4_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od4_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od4_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od4_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od4_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od4_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od4_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od4_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od4_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od4_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od4_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od4_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od4_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od4_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od4_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od4_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od4_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od4_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od4_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od4_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od4_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od4_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od4_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od4_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od4_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od4_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od4_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od4_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od4_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od4_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od4_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od4_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od4_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od4_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od4_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od4_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od4_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od4_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od4_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od4_59 <|
  hr
private theorem b6r2b_03b_od4_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r2b_03b_pPos b6r2b_03b_pNeg b6r2b_03b_pPosCol b6r2b_03b_pNegCol
      20729 20736 55920 55940 40000 4
      48 1
      4245 256 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r2b_03b_pPos b6r2b_03b_pNeg b6r2b_03b_pPosCol b6r2b_03b_pNegCol
      20729 20736 55920 55940 40000 4
      48 1
      1989 256 (b6r2b_03b_od4_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od4_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od4_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od4_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od4_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od4_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od4_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od4_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od4_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od4_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od4_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od4_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od4_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od4_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od4_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od4_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od4_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od4_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od4_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od4_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od4_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od4_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od4_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od4_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od4_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od4_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od4_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od4_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od4_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od4_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od4_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od4_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od4_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od4_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od4_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od4_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od4_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od4_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od4_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od4_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od4_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od4_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od4_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od4_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od4_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od4_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od4_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od4_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od4_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od4_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od4_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od4_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od4_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od4_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od4_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od4_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od4_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od4_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od4_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od4_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od4_119 <|
  hr
private theorem b6r2b_03b_od4_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r2b_03b_pPos b6r2b_03b_pNeg b6r2b_03b_pPosCol b6r2b_03b_pNegCol
      20729 20736 55920 55940 40000 4
      48 1
      4245 256 b6r2b_03b_od4_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od4_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od4_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od4_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od4_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od4_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od4_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od4_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od4_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od4_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od4_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od4_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od4_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od4_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od4_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od4_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od4_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od4_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od4_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od4_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od4_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od4_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od4_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od4_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od4_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od4_144 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem b6r2b_03b_od4_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r2b_03b_pPos b6r2b_03b_pNeg b6r2b_03b_pPosCol b6r2b_03b_pNegCol
      20729 20736 55920 55940 40000 4
      48 1
      5 1 b6r2b_03b_od4_boxes = true :=
  b6r2b_03b_od4_ok_s0 <|
  b6r2b_03b_od4_ok_s1 <|
  b6r2b_03b_od4_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
