/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6SL03Core

/-!
# Mixed Odd Chunk 1 for `[0.51805,0.5184]x[1.39675,1.397]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [1..1]` for `b6sl_03` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b6sl_03_od1_0 :
    b6sl_03_odBoxOk 1
      ⟨1024, 1025, 512, 52, 18, 4, true⟩ = true := by
  decide +kernel
private theorem b6sl_03_od1_1 :
    b6sl_03_odBoxOk 1
      ⟨1025, 1027, 512, 52, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b6sl_03_od1_2 :
    b6sl_03_odBoxOk 1
      ⟨1027, 1031, 512, 46, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b6sl_03_od1_3 :
    b6sl_03_odBoxOk 1
      ⟨1031, 1039, 512, 46, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b6sl_03_od1_4 :
    b6sl_03_odBoxOk 1
      ⟨1039, 1055, 512, 46, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b6sl_03_od1_5 :
    b6sl_03_odBoxOk 1
      ⟨1055, 1087, 512, 46, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b6sl_03_od1_6 :
    b6sl_03_odBoxOk 1
      ⟨1087, 1151, 512, 46, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6sl_03_od1_7 :
    b6sl_03_odBoxOk 1
      ⟨1151, 1215, 512, 46, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b6sl_03_od1_8 :
    b6sl_03_odBoxOk 1
      ⟨1215, 1279, 512, 46, 9, 3, true⟩ = true := by
  decide +kernel
private theorem b6sl_03_od1_9 :
    b6sl_03_odBoxOk 1
      ⟨1279, 1343, 512, 46, 9, 3, true⟩ = true := by
  decide +kernel
private theorem b6sl_03_od1_10 :
    b6sl_03_odBoxOk 1
      ⟨1343, 1407, 512, 46, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od1_11 :
    b6sl_03_odBoxOk 1
      ⟨1407, 1471, 512, 46, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od1_12 :
    b6sl_03_odBoxOk 1
      ⟨1471, 1535, 512, 46, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od1_13 :
    b6sl_03_odBoxOk 1
      ⟨1535, 1599, 512, 46, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od1_14 :
    b6sl_03_odBoxOk 1
      ⟨1599, 1663, 512, 45, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od1_15 :
    b6sl_03_odBoxOk 1
      ⟨1663, 1727, 512, 45, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od1_16 :
    b6sl_03_odBoxOk 1
      ⟨1727, 1791, 512, 45, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od1_17 :
    b6sl_03_odBoxOk 1
      ⟨1791, 1855, 512, 45, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od1_18 :
    b6sl_03_odBoxOk 1
      ⟨1855, 1919, 512, 45, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od1_19 :
    b6sl_03_odBoxOk 1
      ⟨1919, 1983, 512, 45, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od1_20 :
    b6sl_03_odBoxOk 1
      ⟨1983, 2047, 512, 45, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od1_21 :
    b6sl_03_odBoxOk 1
      ⟨2047, 2111, 512, 45, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od1_22 :
    b6sl_03_odBoxOk 1
      ⟨2111, 2175, 512, 44, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od1_23 :
    b6sl_03_odBoxOk 1
      ⟨2175, 2239, 512, 44, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od1_24 :
    b6sl_03_odBoxOk 1
      ⟨2239, 2303, 512, 44, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od1_25 :
    b6sl_03_odBoxOk 1
      ⟨2303, 2367, 512, 44, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od1_26 :
    b6sl_03_odBoxOk 1
      ⟨2367, 2431, 512, 44, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od1_27 :
    b6sl_03_odBoxOk 1
      ⟨2431, 2495, 512, 44, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od1_28 :
    b6sl_03_odBoxOk 1
      ⟨2495, 2559, 512, 44, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od1_29 :
    b6sl_03_odBoxOk 1
      ⟨2559, 2623, 512, 44, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od1_30 :
    b6sl_03_odBoxOk 1
      ⟨2623, 2687, 512, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od1_31 :
    b6sl_03_odBoxOk 1
      ⟨2687, 2751, 512, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od1_32 :
    b6sl_03_odBoxOk 1
      ⟨2751, 2815, 512, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od1_33 :
    b6sl_03_odBoxOk 1
      ⟨2815, 2879, 512, 43, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od1_34 :
    b6sl_03_odBoxOk 1
      ⟨2879, 2943, 512, 43, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od1_35 :
    b6sl_03_odBoxOk 1
      ⟨2943, 3007, 512, 43, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od1_36 :
    b6sl_03_odBoxOk 1
      ⟨3007, 3071, 512, 43, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od1_37 :
    b6sl_03_odBoxOk 1
      ⟨3071, 3135, 512, 43, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od1_38 :
    b6sl_03_odBoxOk 1
      ⟨3135, 3199, 512, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od1_39 :
    b6sl_03_odBoxOk 1
      ⟨3199, 3263, 512, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od1_40 :
    b6sl_03_odBoxOk 1
      ⟨3263, 3327, 512, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od1_41 :
    b6sl_03_odBoxOk 1
      ⟨3327, 3391, 512, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od1_42 :
    b6sl_03_odBoxOk 1
      ⟨3391, 3455, 512, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od1_43 :
    b6sl_03_odBoxOk 1
      ⟨3455, 3519, 512, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od1_44 :
    b6sl_03_odBoxOk 1
      ⟨3519, 3647, 512, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od1_45 :
    b6sl_03_odBoxOk 1
      ⟨3647, 3775, 512, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od1_46 :
    b6sl_03_odBoxOk 1
      ⟨3775, 3903, 512, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od1_47 :
    b6sl_03_odBoxOk 1
      ⟨3903, 4031, 512, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od1_48 :
    b6sl_03_odBoxOk 1
      ⟨4031, 4159, 512, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od1_49 :
    b6sl_03_odBoxOk 1
      ⟨4159, 4287, 512, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od1_50 :
    b6sl_03_odBoxOk 1
      ⟨4287, 4415, 512, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od1_51 :
    b6sl_03_odBoxOk 1
      ⟨4415, 4543, 512, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od1_52 :
    b6sl_03_odBoxOk 1
      ⟨4543, 4607, 512, 40, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od1_53 :
    b6sl_03_odBoxOk 1
      ⟨4607, 4671, 512, 40, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od1_54 :
    b6sl_03_odBoxOk 1
      ⟨4671, 4735, 512, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od1_55 :
    b6sl_03_odBoxOk 1
      ⟨4735, 4799, 512, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od1_56 :
    b6sl_03_odBoxOk 1
      ⟨4799, 4863, 512, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od1_57 :
    b6sl_03_odBoxOk 1
      ⟨4863, 4927, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od1_58 :
    b6sl_03_odBoxOk 1
      ⟨4927, 4991, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od1_59 :
    b6sl_03_odBoxOk 1
      ⟨4991, 5055, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od1_60 :
    b6sl_03_odBoxOk 1
      ⟨5055, 5119, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od1_61 :
    b6sl_03_odBoxOk 1
      ⟨5119, 5183, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od1_62 :
    b6sl_03_odBoxOk 1
      ⟨5183, 5247, 512, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od1_63 :
    b6sl_03_odBoxOk 1
      ⟨5247, 5311, 512, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od1_64 :
    b6sl_03_odBoxOk 1
      ⟨5311, 5375, 512, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od1_65 :
    b6sl_03_odBoxOk 1
      ⟨5375, 5439, 512, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od1_66 :
    b6sl_03_odBoxOk 1
      ⟨5439, 5503, 512, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od1_67 :
    b6sl_03_odBoxOk 1
      ⟨5503, 5567, 512, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od1_68 :
    b6sl_03_odBoxOk 1
      ⟨5567, 5631, 512, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od1_69 :
    b6sl_03_odBoxOk 1
      ⟨5631, 5695, 512, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od1_70 :
    b6sl_03_odBoxOk 1
      ⟨5695, 5759, 512, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od1_71 :
    b6sl_03_odBoxOk 1
      ⟨5759, 5823, 512, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od1_72 :
    b6sl_03_odBoxOk 1
      ⟨5823, 5887, 512, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od1_73 :
    b6sl_03_odBoxOk 1
      ⟨5887, 5951, 512, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od1_74 :
    b6sl_03_odBoxOk 1
      ⟨5951, 6015, 512, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od1_75 :
    b6sl_03_odBoxOk 1
      ⟨6015, 6079, 512, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od1_76 :
    b6sl_03_odBoxOk 1
      ⟨6079, 6143, 512, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od1_77 :
    b6sl_03_odBoxOk 1
      ⟨6143, 6207, 512, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od1_78 :
    b6sl_03_odBoxOk 1
      ⟨6207, 6271, 512, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od1_79 :
    b6sl_03_odBoxOk 1
      ⟨6271, 6335, 512, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od1_80 :
    b6sl_03_odBoxOk 1
      ⟨6335, 6399, 512, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od1_81 :
    b6sl_03_odBoxOk 1
      ⟨6399, 6463, 512, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od1_82 :
    b6sl_03_odBoxOk 1
      ⟨6463, 6527, 512, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od1_83 :
    b6sl_03_odBoxOk 1
      ⟨6527, 6591, 512, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od1_84 :
    b6sl_03_odBoxOk 1
      ⟨6591, 6655, 512, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od1_85 :
    b6sl_03_odBoxOk 1
      ⟨6655, 6719, 512, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od1_86 :
    b6sl_03_odBoxOk 1
      ⟨6719, 6847, 512, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od1_87 :
    b6sl_03_odBoxOk 1
      ⟨6847, 6975, 512, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od1_88 :
    b6sl_03_odBoxOk 1
      ⟨6975, 7103, 512, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od1_89 :
    b6sl_03_odBoxOk 1
      ⟨7103, 7231, 512, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od1_90 :
    b6sl_03_odBoxOk 1
      ⟨7231, 7359, 512, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od1_91 :
    b6sl_03_odBoxOk 1
      ⟨7359, 7487, 512, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od1_92 :
    b6sl_03_odBoxOk 1
      ⟨7487, 7615, 512, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od1_93 :
    b6sl_03_odBoxOk 1
      ⟨7615, 7743, 512, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od1_94 :
    b6sl_03_odBoxOk 1
      ⟨7743, 7871, 512, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od1_95 :
    b6sl_03_odBoxOk 1
      ⟨7871, 7999, 512, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od1_96 :
    b6sl_03_odBoxOk 1
      ⟨7999, 8255, 512, 33, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od1_97 :
    b6sl_03_odBoxOk 1
      ⟨8255, 8511, 512, 32, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od1_98 :
    b6sl_03_odBoxOk 1
      ⟨8511, 8767, 512, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od1_99 :
    b6sl_03_odBoxOk 1
      ⟨8767, 9023, 512, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od1_100 :
    b6sl_03_odBoxOk 1
      ⟨9023, 9279, 512, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od1_101 :
    b6sl_03_odBoxOk 1
      ⟨9279, 9535, 512, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od1_102 :
    b6sl_03_odBoxOk 1
      ⟨9535, 9791, 512, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od1_103 :
    b6sl_03_odBoxOk 1
      ⟨9791, 10047, 512, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od1_104 :
    b6sl_03_odBoxOk 1
      ⟨10047, 10303, 512, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od1_105 :
    b6sl_03_odBoxOk 1
      ⟨10303, 10559, 512, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od1_106 :
    b6sl_03_odBoxOk 1
      ⟨10559, 10815, 512, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od1_107 :
    b6sl_03_odBoxOk 1
      ⟨10815, 11327, 512, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od1_108 :
    b6sl_03_odBoxOk 1
      ⟨11327, 11839, 512, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od1_109 :
    b6sl_03_odBoxOk 1
      ⟨11839, 12351, 512, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od1_110 :
    b6sl_03_odBoxOk 1
      ⟨12351, 12863, 512, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od1_111 :
    b6sl_03_odBoxOk 1
      ⟨12863, 13375, 512, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od1_112 :
    b6sl_03_odBoxOk 1
      ⟨13375, 13887, 512, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od1_113 :
    b6sl_03_odBoxOk 1
      ⟨13887, 14399, 512, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od1_114 :
    b6sl_03_odBoxOk 1
      ⟨14399, 14911, 512, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od1_115 :
    b6sl_03_odBoxOk 1
      ⟨14911, 15423, 512, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od1_116 :
    b6sl_03_odBoxOk 1
      ⟨15423, 15935, 512, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od1_117 :
    b6sl_03_odBoxOk 1
      ⟨15935, 16447, 512, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od1_118 :
    b6sl_03_odBoxOk 1
      ⟨16447, 17471, 512, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od1_119 :
    b6sl_03_odBoxOk 1
      ⟨17471, 18495, 512, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od1_120 :
    b6sl_03_odBoxOk 1
      ⟨18495, 19519, 512, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od1_121 :
    b6sl_03_odBoxOk 1
      ⟨19519, 20543, 512, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od1_122 :
    b6sl_03_odBoxOk 1
      ⟨20543, 21567, 512, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od1_123 :
    b6sl_03_odBoxOk 1
      ⟨21567, 22591, 512, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od1_124 :
    b6sl_03_odBoxOk 1
      ⟨45182, 47167, 1024, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od1_125 :
    b6sl_03_odBoxOk 1
      ⟨47167, 49152, 1024, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od1_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6sl_03_pPos b6sl_03_pNeg b6sl_03_pPosCol b6sl_03_pNegCol
      10361 10368 27935 27940 20000 1
      48 1
      5055 512 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6sl_03_pPos b6sl_03_pNeg b6sl_03_pPosCol b6sl_03_pNegCol
      10361 10368 27935 27940 20000 1
      48 1
      2 1 (b6sl_03_od1_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od1_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od1_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od1_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od1_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od1_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od1_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od1_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od1_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od1_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od1_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od1_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od1_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od1_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od1_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od1_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od1_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od1_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od1_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od1_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od1_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od1_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od1_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od1_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od1_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od1_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od1_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od1_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od1_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od1_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od1_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od1_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od1_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od1_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od1_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od1_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od1_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od1_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od1_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od1_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od1_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od1_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od1_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od1_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od1_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od1_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od1_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od1_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od1_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od1_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od1_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od1_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od1_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od1_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od1_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od1_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od1_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od1_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od1_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od1_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od1_59 <|
  hr
private theorem b6sl_03_od1_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6sl_03_pPos b6sl_03_pNeg b6sl_03_pPosCol b6sl_03_pNegCol
      10361 10368 27935 27940 20000 1
      48 1
      18495 512 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6sl_03_pPos b6sl_03_pNeg b6sl_03_pPosCol b6sl_03_pNegCol
      10361 10368 27935 27940 20000 1
      48 1
      5055 512 (b6sl_03_od1_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od1_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od1_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od1_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od1_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od1_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od1_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od1_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od1_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od1_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od1_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od1_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od1_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od1_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od1_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od1_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od1_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od1_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od1_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od1_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od1_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od1_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od1_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od1_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od1_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od1_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od1_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od1_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od1_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od1_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od1_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od1_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od1_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od1_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od1_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od1_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od1_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od1_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od1_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od1_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od1_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od1_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od1_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od1_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od1_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od1_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od1_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od1_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od1_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od1_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od1_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od1_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od1_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od1_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od1_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od1_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od1_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od1_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od1_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od1_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od1_119 <|
  hr
private theorem b6sl_03_od1_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6sl_03_pPos b6sl_03_pNeg b6sl_03_pPosCol b6sl_03_pNegCol
      10361 10368 27935 27940 20000 1
      48 1
      18495 512 b6sl_03_od1_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od1_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od1_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od1_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od1_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od1_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od1_125 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem b6sl_03_od1_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6sl_03_pPos b6sl_03_pNeg b6sl_03_pPosCol b6sl_03_pNegCol
      10361 10368 27935 27940 20000 1
      48 1
      2 1 b6sl_03_od1_boxes = true :=
  b6sl_03_od1_ok_s0 <|
  b6sl_03_od1_ok_s1 <|
  b6sl_03_od1_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
