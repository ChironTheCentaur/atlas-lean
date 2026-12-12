/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T1107Core

/-!
# Mixed Odd Chunk 5 for `[0.516,0.517]x[1.4055,1.406]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [5..5]` for `m9t11_07` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9t11_07_od5_0 :
    m9t11_07_odBoxOk 5
      ⟨192, 193, 32, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t11_07_od5_1 :
    m9t11_07_odBoxOk 5
      ⟨193, 194, 32, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t11_07_od5_2 :
    m9t11_07_odBoxOk 5
      ⟨194, 195, 32, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m9t11_07_od5_3 :
    m9t11_07_odBoxOk 5
      ⟨195, 196, 32, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m9t11_07_od5_4 :
    m9t11_07_odBoxOk 5
      ⟨196, 197, 32, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m9t11_07_od5_5 :
    m9t11_07_odBoxOk 5
      ⟨197, 198, 32, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m9t11_07_od5_6 :
    m9t11_07_odBoxOk 5
      ⟨198, 199, 32, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m9t11_07_od5_7 :
    m9t11_07_odBoxOk 5
      ⟨199, 200, 32, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m9t11_07_od5_8 :
    m9t11_07_odBoxOk 5
      ⟨200, 201, 32, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m9t11_07_od5_9 :
    m9t11_07_odBoxOk 5
      ⟨201, 202, 32, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m9t11_07_od5_10 :
    m9t11_07_odBoxOk 5
      ⟨202, 203, 32, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m9t11_07_od5_11 :
    m9t11_07_odBoxOk 5
      ⟨203, 204, 32, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m9t11_07_od5_12 :
    m9t11_07_odBoxOk 5
      ⟨204, 205, 32, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t11_07_od5_13 :
    m9t11_07_odBoxOk 5
      ⟨205, 206, 32, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t11_07_od5_14 :
    m9t11_07_odBoxOk 5
      ⟨206, 207, 32, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t11_07_od5_15 :
    m9t11_07_odBoxOk 5
      ⟨207, 208, 32, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9t11_07_od5_16 :
    m9t11_07_odBoxOk 5
      ⟨416, 417, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_07_od5_17 :
    m9t11_07_odBoxOk 5
      ⟨417, 418, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_07_od5_18 :
    m9t11_07_odBoxOk 5
      ⟨418, 419, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_07_od5_19 :
    m9t11_07_odBoxOk 5
      ⟨419, 420, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_07_od5_20 :
    m9t11_07_odBoxOk 5
      ⟨420, 421, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_07_od5_21 :
    m9t11_07_odBoxOk 5
      ⟨421, 422, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_07_od5_22 :
    m9t11_07_odBoxOk 5
      ⟨422, 423, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_07_od5_23 :
    m9t11_07_odBoxOk 5
      ⟨423, 424, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_07_od5_24 :
    m9t11_07_odBoxOk 5
      ⟨424, 425, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_07_od5_25 :
    m9t11_07_odBoxOk 5
      ⟨425, 426, 64, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_07_od5_26 :
    m9t11_07_odBoxOk 5
      ⟨426, 427, 64, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_07_od5_27 :
    m9t11_07_odBoxOk 5
      ⟨854, 855, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_07_od5_28 :
    m9t11_07_odBoxOk 5
      ⟨855, 856, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_07_od5_29 :
    m9t11_07_odBoxOk 5
      ⟨856, 857, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_07_od5_30 :
    m9t11_07_odBoxOk 5
      ⟨857, 858, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_07_od5_31 :
    m9t11_07_odBoxOk 5
      ⟨858, 859, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_07_od5_32 :
    m9t11_07_odBoxOk 5
      ⟨859, 860, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_07_od5_33 :
    m9t11_07_odBoxOk 5
      ⟨860, 861, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_07_od5_34 :
    m9t11_07_odBoxOk 5
      ⟨861, 862, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_07_od5_35 :
    m9t11_07_odBoxOk 5
      ⟨862, 863, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_07_od5_36 :
    m9t11_07_odBoxOk 5
      ⟨863, 864, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_07_od5_37 :
    m9t11_07_odBoxOk 5
      ⟨864, 865, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_07_od5_38 :
    m9t11_07_odBoxOk 5
      ⟨865, 866, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_07_od5_39 :
    m9t11_07_odBoxOk 5
      ⟨866, 867, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_07_od5_40 :
    m9t11_07_odBoxOk 5
      ⟨867, 869, 128, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_07_od5_41 :
    m9t11_07_odBoxOk 5
      ⟨869, 871, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_07_od5_42 :
    m9t11_07_odBoxOk 5
      ⟨871, 873, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_07_od5_43 :
    m9t11_07_odBoxOk 5
      ⟨873, 875, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_07_od5_44 :
    m9t11_07_odBoxOk 5
      ⟨875, 877, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_07_od5_45 :
    m9t11_07_odBoxOk 5
      ⟨877, 879, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_07_od5_46 :
    m9t11_07_odBoxOk 5
      ⟨879, 881, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_07_od5_47 :
    m9t11_07_odBoxOk 5
      ⟨881, 883, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_07_od5_48 :
    m9t11_07_odBoxOk 5
      ⟨883, 885, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_07_od5_49 :
    m9t11_07_odBoxOk 5
      ⟨885, 889, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_07_od5_50 :
    m9t11_07_odBoxOk 5
      ⟨889, 893, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_07_od5_51 :
    m9t11_07_odBoxOk 5
      ⟨893, 897, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_07_od5_52 :
    m9t11_07_odBoxOk 5
      ⟨897, 901, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_07_od5_53 :
    m9t11_07_odBoxOk 5
      ⟨901, 905, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_07_od5_54 :
    m9t11_07_odBoxOk 5
      ⟨905, 909, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_07_od5_55 :
    m9t11_07_odBoxOk 5
      ⟨909, 913, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_07_od5_56 :
    m9t11_07_odBoxOk 5
      ⟨913, 917, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_07_od5_57 :
    m9t11_07_odBoxOk 5
      ⟨917, 921, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_07_od5_58 :
    m9t11_07_odBoxOk 5
      ⟨921, 925, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_07_od5_59 :
    m9t11_07_odBoxOk 5
      ⟨925, 933, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_07_od5_60 :
    m9t11_07_odBoxOk 5
      ⟨933, 941, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_07_od5_61 :
    m9t11_07_odBoxOk 5
      ⟨941, 949, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_07_od5_62 :
    m9t11_07_odBoxOk 5
      ⟨949, 957, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_07_od5_63 :
    m9t11_07_odBoxOk 5
      ⟨957, 965, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_07_od5_64 :
    m9t11_07_odBoxOk 5
      ⟨965, 973, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_07_od5_65 :
    m9t11_07_odBoxOk 5
      ⟨973, 981, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_07_od5_66 :
    m9t11_07_odBoxOk 5
      ⟨981, 989, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_07_od5_67 :
    m9t11_07_odBoxOk 5
      ⟨989, 997, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_07_od5_68 :
    m9t11_07_odBoxOk 5
      ⟨997, 1013, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_07_od5_69 :
    m9t11_07_odBoxOk 5
      ⟨1013, 1029, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_07_od5_70 :
    m9t11_07_odBoxOk 5
      ⟨1029, 1045, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_07_od5_71 :
    m9t11_07_odBoxOk 5
      ⟨1045, 1061, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_07_od5_72 :
    m9t11_07_odBoxOk 5
      ⟨1061, 1077, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_07_od5_73 :
    m9t11_07_odBoxOk 5
      ⟨1077, 1093, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_07_od5_74 :
    m9t11_07_odBoxOk 5
      ⟨1093, 1109, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_07_od5_75 :
    m9t11_07_odBoxOk 5
      ⟨1109, 1125, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_07_od5_76 :
    m9t11_07_odBoxOk 5
      ⟨1125, 1141, 128, 40, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_07_od5_77 :
    m9t11_07_odBoxOk 5
      ⟨1141, 1173, 128, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_07_od5_78 :
    m9t11_07_odBoxOk 5
      ⟨1173, 1205, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_07_od5_79 :
    m9t11_07_odBoxOk 5
      ⟨1205, 1237, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_07_od5_80 :
    m9t11_07_odBoxOk 5
      ⟨1237, 1269, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_07_od5_81 :
    m9t11_07_odBoxOk 5
      ⟨1269, 1301, 128, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_07_od5_82 :
    m9t11_07_odBoxOk 5
      ⟨1301, 1333, 128, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_07_od5_83 :
    m9t11_07_odBoxOk 5
      ⟨1333, 1365, 128, 38, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_07_od5_84 :
    m9t11_07_odBoxOk 5
      ⟨1365, 1397, 128, 38, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_07_od5_85 :
    m9t11_07_odBoxOk 5
      ⟨1397, 1429, 128, 38, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_07_od5_86 :
    m9t11_07_odBoxOk 5
      ⟨1429, 1493, 128, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_07_od5_87 :
    m9t11_07_odBoxOk 5
      ⟨1493, 1557, 128, 37, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_07_od5_88 :
    m9t11_07_odBoxOk 5
      ⟨1557, 1621, 128, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_07_od5_89 :
    m9t11_07_odBoxOk 5
      ⟨1621, 1685, 128, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_07_od5_90 :
    m9t11_07_odBoxOk 5
      ⟨1685, 1749, 128, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_07_od5_91 :
    m9t11_07_odBoxOk 5
      ⟨1749, 1813, 128, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_07_od5_92 :
    m9t11_07_odBoxOk 5
      ⟨1813, 1877, 128, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_07_od5_93 :
    m9t11_07_odBoxOk 5
      ⟨1877, 1941, 128, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_07_od5_94 :
    m9t11_07_odBoxOk 5
      ⟨1941, 2069, 128, 33, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_07_od5_95 :
    m9t11_07_odBoxOk 5
      ⟨2069, 2197, 128, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_07_od5_96 :
    m9t11_07_odBoxOk 5
      ⟨2197, 2325, 128, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_07_od5_97 :
    m9t11_07_odBoxOk 5
      ⟨2325, 2453, 128, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_07_od5_98 :
    m9t11_07_odBoxOk 5
      ⟨2453, 2581, 128, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_07_od5_99 :
    m9t11_07_odBoxOk 5
      ⟨2581, 2709, 128, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_07_od5_100 :
    m9t11_07_odBoxOk 5
      ⟨2709, 2837, 128, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_07_od5_101 :
    m9t11_07_odBoxOk 5
      ⟨2837, 2965, 128, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_07_od5_102 :
    m9t11_07_odBoxOk 5
      ⟨2965, 3221, 128, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_07_od5_103 :
    m9t11_07_odBoxOk 5
      ⟨3221, 3477, 128, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_07_od5_104 :
    m9t11_07_odBoxOk 5
      ⟨3477, 3733, 128, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_07_od5_105 :
    m9t11_07_odBoxOk 5
      ⟨3733, 3989, 128, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_07_od5_106 :
    m9t11_07_odBoxOk 5
      ⟨3989, 4245, 128, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_07_od5_107 :
    m9t11_07_odBoxOk 5
      ⟨4245, 4501, 128, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_07_od5_108 :
    m9t11_07_odBoxOk 5
      ⟨4501, 4757, 128, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_07_od5_109 :
    m9t11_07_odBoxOk 5
      ⟨4757, 5269, 128, 11, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_07_od5_110 :
    m9t11_07_odBoxOk 5
      ⟨5269, 5781, 128, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_07_od5_111 :
    m9t11_07_odBoxOk 5
      ⟨5781, 6144, 128, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_07_od5_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t11_07_pPos m9t11_07_pNeg m9t11_07_pPosCol m9t11_07_pNegCol
      1032 1034 2811 2812 2000 5
      48 1
      933 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t11_07_pPos m9t11_07_pNeg m9t11_07_pPosCol m9t11_07_pNegCol
      1032 1034 2811 2812 2000 5
      48 1
      6 1 (m9t11_07_od5_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_07_od5_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_07_od5_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_07_od5_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_07_od5_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_07_od5_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_07_od5_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_07_od5_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_07_od5_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_07_od5_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_07_od5_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_07_od5_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_07_od5_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_07_od5_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_07_od5_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_07_od5_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_07_od5_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_07_od5_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_07_od5_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_07_od5_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_07_od5_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_07_od5_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_07_od5_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_07_od5_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_07_od5_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_07_od5_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_07_od5_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_07_od5_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_07_od5_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_07_od5_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_07_od5_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_07_od5_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_07_od5_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_07_od5_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_07_od5_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_07_od5_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_07_od5_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_07_od5_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_07_od5_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_07_od5_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_07_od5_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_07_od5_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_07_od5_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_07_od5_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_07_od5_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_07_od5_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_07_od5_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_07_od5_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_07_od5_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_07_od5_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_07_od5_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_07_od5_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_07_od5_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_07_od5_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_07_od5_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_07_od5_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_07_od5_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_07_od5_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_07_od5_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_07_od5_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_07_od5_59 <|
  hr
private theorem m9t11_07_od5_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t11_07_pPos m9t11_07_pNeg m9t11_07_pPosCol m9t11_07_pNegCol
      1032 1034 2811 2812 2000 5
      48 1
      933 128 m9t11_07_od5_boxes_c1 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_07_od5_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_07_od5_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_07_od5_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_07_od5_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_07_od5_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_07_od5_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_07_od5_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_07_od5_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_07_od5_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_07_od5_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_07_od5_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_07_od5_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_07_od5_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_07_od5_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_07_od5_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_07_od5_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_07_od5_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_07_od5_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_07_od5_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_07_od5_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_07_od5_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_07_od5_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_07_od5_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_07_od5_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_07_od5_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_07_od5_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_07_od5_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_07_od5_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_07_od5_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_07_od5_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_07_od5_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_07_od5_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_07_od5_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_07_od5_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_07_od5_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_07_od5_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_07_od5_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_07_od5_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_07_od5_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_07_od5_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_07_od5_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_07_od5_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_07_od5_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_07_od5_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_07_od5_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_07_od5_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_07_od5_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_07_od5_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_07_od5_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_07_od5_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_07_od5_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_07_od5_111 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m9t11_07_od5_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t11_07_pPos m9t11_07_pNeg m9t11_07_pPosCol m9t11_07_pNegCol
      1032 1034 2811 2812 2000 5
      48 1
      6 1 m9t11_07_od5_boxes = true :=
  m9t11_07_od5_ok_s0 <|
  m9t11_07_od5_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
