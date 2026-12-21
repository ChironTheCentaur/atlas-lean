/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP061Core

/-!
# Parent Odd Continuum Chunk 4 for `[5177/10000,324/625]x[6999/5000,13999/10000]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp061_od4_s0_0 :
    pcp061_odBoxOk 4
      ⟨160, 161, 32, 43, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp061_od4_s0_1 :
    pcp061_odBoxOk 4
      ⟨161, 163, 32, 43, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp061_od4_s0_2 :
    pcp061_odBoxOk 4
      ⟨163, 165, 32, 43, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp061_od4_s0_3 :
    pcp061_odBoxOk 4
      ⟨165, 169, 32, 43, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp061_od4_s0_4 :
    pcp061_odBoxOk 4
      ⟨169, 173, 32, 43, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp061_od4_s0_5 :
    pcp061_odBoxOk 4
      ⟨173, 177, 32, 43, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp061_od4_s0_6 :
    pcp061_odBoxOk 4
      ⟨177, 179, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp061_od4_s0_7 :
    pcp061_odBoxOk 4
      ⟨179, 181, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp061_od4_s0_8 :
    pcp061_odBoxOk 4
      ⟨181, 183, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp061_od4_s0_9 :
    pcp061_odBoxOk 4
      ⟨183, 185, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp061_od4_s0_10 :
    pcp061_odBoxOk 4
      ⟨185, 187, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp061_od4_s0_11 :
    pcp061_odBoxOk 4
      ⟨187, 188, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp061_od4_s0_12 :
    pcp061_odBoxOk 4
      ⟨188, 189, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp061_od4_s0_13 :
    pcp061_odBoxOk 4
      ⟨189, 190, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp061_od4_s0_14 :
    pcp061_odBoxOk 4
      ⟨190, 191, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp061_od4_s0_15 :
    pcp061_odBoxOk 4
      ⟨191, 192, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp061_od4_s0_16 :
    pcp061_odBoxOk 4
      ⟨192, 193, 32, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp061_od4_s0_17 :
    pcp061_odBoxOk 4
      ⟨193, 194, 32, 42, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp061_od4_s0_18 :
    pcp061_odBoxOk 4
      ⟨388, 389, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp061_od4_s0_19 :
    pcp061_odBoxOk 4
      ⟨389, 390, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp061_od4_s0_20 :
    pcp061_odBoxOk 4
      ⟨390, 391, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp061_od4_s0_21 :
    pcp061_odBoxOk 4
      ⟨782, 783, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp061_od4_s0_22 :
    pcp061_odBoxOk 4
      ⟨783, 784, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp061_od4_s0_23 :
    pcp061_odBoxOk 4
      ⟨784, 785, 128, 42, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp061_od4_s0_24 :
    pcp061_odBoxOk 4
      ⟨1570, 1571, 256, 48, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp061_od4_s0_25 :
    pcp061_odBoxOk 4
      ⟨1571, 1572, 256, 48, 17, 1, false⟩ = true := by
  decide +kernel
theorem pcp061_od4_s0_26 :
    pcp061_odBoxOk 4
      ⟨3144, 3145, 512, 48, 17, 1, false⟩ = true := by
  decide +kernel
theorem pcp061_od4_s0_27 :
    pcp061_odBoxOk 4
      ⟨6290, 6291, 1024, 48, 17, 1, false⟩ = true := by
  decide +kernel
theorem pcp061_od4_s0_28 :
    pcp061_odBoxOk 4
      ⟨6291, 6292, 1024, 48, 19, 1, false⟩ = true := by
  decide +kernel
theorem pcp061_od4_s0_29 :
    pcp061_odBoxOk 4
      ⟨6292, 6293, 1024, 48, 18, 1, false⟩ = true := by
  decide +kernel
theorem pcp061_od4_s0_30 :
    pcp061_odBoxOk 4
      ⟨6293, 6295, 1024, 48, 17, 1, false⟩ = true := by
  decide +kernel
theorem pcp061_od4_s0_31 :
    pcp061_odBoxOk 4
      ⟨6295, 6299, 1024, 48, 17, 1, false⟩ = true := by
  decide +kernel
theorem pcp061_od4_s0_32 :
    pcp061_odBoxOk 4
      ⟨6299, 6303, 1024, 48, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp061_od4_s0_33 :
    pcp061_odBoxOk 4
      ⟨6303, 6311, 1024, 42, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp061_od4_s0_34 :
    pcp061_odBoxOk 4
      ⟨6311, 6319, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp061_od4_s0_35 :
    pcp061_odBoxOk 4
      ⟨6319, 6335, 1024, 42, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp061_od4_s0_36 :
    pcp061_odBoxOk 4
      ⟨6335, 6351, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp061_od4_s0_37 :
    pcp061_odBoxOk 4
      ⟨6351, 6367, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp061_od4_s0_38 :
    pcp061_odBoxOk 4
      ⟨6367, 6399, 1024, 42, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp061_od4_s0_39 :
    pcp061_odBoxOk 4
      ⟨6399, 6431, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp061_od4_s0_40 :
    pcp061_odBoxOk 4
      ⟨6431, 6463, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp061_od4_s0_41 :
    pcp061_odBoxOk 4
      ⟨6463, 6495, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp061_od4_s0_42 :
    pcp061_odBoxOk 4
      ⟨6495, 6527, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp061_od4_s0_43 :
    pcp061_odBoxOk 4
      ⟨6527, 6591, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp061_od4_s0_44 :
    pcp061_odBoxOk 4
      ⟨6591, 6655, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp061_od4_s0_45 :
    pcp061_odBoxOk 4
      ⟨6655, 6719, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp061_od4_s0_46 :
    pcp061_odBoxOk 4
      ⟨6719, 6783, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp061_od4_s0_47 :
    pcp061_odBoxOk 4
      ⟨6783, 6847, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp061_od4_s0_48 :
    pcp061_odBoxOk 4
      ⟨6847, 6911, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp061_od4_s0_49 :
    pcp061_odBoxOk 4
      ⟨6911, 6975, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp061_od4_s0_50 :
    pcp061_odBoxOk 4
      ⟨6975, 7103, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp061_od4_s0_51 :
    pcp061_odBoxOk 4
      ⟨7103, 7231, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp061_od4_s0_52 :
    pcp061_odBoxOk 4
      ⟨7231, 7359, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp061_od4_s0_53 :
    pcp061_odBoxOk 4
      ⟨7359, 7487, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp061_od4_s0_54 :
    pcp061_odBoxOk 4
      ⟨7487, 7615, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp061_od4_s0_55 :
    pcp061_odBoxOk 4
      ⟨7615, 7743, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp061_od4_s0_56 :
    pcp061_odBoxOk 4
      ⟨7743, 7871, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp061_od4_s0_57 :
    pcp061_odBoxOk 4
      ⟨7871, 7999, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp061_od4_s0_58 :
    pcp061_odBoxOk 4
      ⟨7999, 8127, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp061_od4_s0_59 :
    pcp061_odBoxOk 4
      ⟨8127, 8255, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp061_od4_s0_60 :
    pcp061_odBoxOk 4
      ⟨8255, 8383, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp061_od4_s0_61 :
    pcp061_odBoxOk 4
      ⟨8383, 8511, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp061_od4_s0_62 :
    pcp061_odBoxOk 4
      ⟨8511, 8639, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp061_od4_s0_63 :
    pcp061_odBoxOk 4
      ⟨8639, 8767, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp061_od4_s0_64 :
    pcp061_odBoxOk 4
      ⟨8767, 8895, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp061_od4_s0_65 :
    pcp061_odBoxOk 4
      ⟨8895, 9023, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp061_od4_s0_66 :
    pcp061_odBoxOk 4
      ⟨9023, 9151, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp061_od4_s0_67 :
    pcp061_odBoxOk 4
      ⟨9151, 9279, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp061_od4_s0_68 :
    pcp061_odBoxOk 4
      ⟨9279, 9407, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp061_od4_s0_69 :
    pcp061_odBoxOk 4
      ⟨9407, 9535, 1024, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp061_od4_s0_70 :
    pcp061_odBoxOk 4
      ⟨9535, 9663, 1024, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp061_od4_s0_71 :
    pcp061_odBoxOk 4
      ⟨9663, 9791, 1024, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp061_od4_s0_72 :
    pcp061_odBoxOk 4
      ⟨9791, 9919, 1024, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp061_od4_s0_73 :
    pcp061_odBoxOk 4
      ⟨9919, 10047, 1024, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp061_od4_s0_74 :
    pcp061_odBoxOk 4
      ⟨10047, 10175, 1024, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp061_od4_s0_75 :
    pcp061_odBoxOk 4
      ⟨10175, 10303, 1024, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp061_od4_s0_76 :
    pcp061_odBoxOk 4
      ⟨10303, 10367, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp061_od4_s0_77 :
    pcp061_odBoxOk 4
      ⟨10367, 10431, 1024, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp061_od4_s0_78 :
    pcp061_odBoxOk 4
      ⟨10431, 10495, 1024, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp061_od4_s0_79 :
    pcp061_odBoxOk 4
      ⟨10495, 10559, 1024, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp061_od4_s0_80 :
    pcp061_odBoxOk 4
      ⟨10559, 10623, 1024, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp061_od4_s0_81 :
    pcp061_odBoxOk 4
      ⟨10623, 10687, 1024, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp061_od4_s0_82 :
    pcp061_odBoxOk 4
      ⟨10687, 10751, 1024, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp061_od4_s0_83 :
    pcp061_odBoxOk 4
      ⟨10751, 10815, 1024, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp061_od4_s0_84 :
    pcp061_odBoxOk 4
      ⟨10815, 10879, 1024, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp061_od4_s0_85 :
    pcp061_odBoxOk 4
      ⟨10879, 10943, 1024, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp061_od4_s0_86 :
    pcp061_odBoxOk 4
      ⟨10943, 11007, 1024, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp061_od4_s0_87 :
    pcp061_odBoxOk 4
      ⟨11007, 11071, 1024, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp061_od4_s0_88 :
    pcp061_odBoxOk 4
      ⟨11071, 11135, 1024, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp061_od4_s0_89 :
    pcp061_odBoxOk 4
      ⟨11135, 11199, 1024, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp061_od4_s0_90 :
    pcp061_odBoxOk 4
      ⟨11199, 11263, 1024, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp061_od4_s0_91 :
    pcp061_odBoxOk 4
      ⟨11263, 11327, 1024, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp061_od4_s0_92 :
    pcp061_odBoxOk 4
      ⟨11327, 11391, 1024, 37, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp061_od4_s0_93 :
    pcp061_odBoxOk 4
      ⟨11391, 11455, 1024, 37, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp061_od4_s0_94 :
    pcp061_odBoxOk 4
      ⟨11455, 11519, 1024, 37, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp061_od4_s0_95 :
    pcp061_odBoxOk 4
      ⟨11519, 11583, 1024, 37, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp061_od4_s0_96 :
    pcp061_odBoxOk 4
      ⟨11583, 11647, 1024, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp061_od4_s0_97 :
    pcp061_odBoxOk 4
      ⟨11647, 11775, 1024, 37, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp061_od4_s0_98 :
    pcp061_odBoxOk 4
      ⟨11775, 11903, 1024, 37, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp061_od4_s0_99 :
    pcp061_odBoxOk 4
      ⟨11903, 12031, 1024, 37, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp061_od4_s0_100 :
    pcp061_odBoxOk 4
      ⟨12031, 12159, 1024, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp061_od4_s0_101 :
    pcp061_odBoxOk 4
      ⟨12159, 12287, 1024, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp061_od4_s0_102 :
    pcp061_odBoxOk 4
      ⟨12287, 12415, 1024, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp061_od4_s0_103 :
    pcp061_odBoxOk 4
      ⟨12415, 12543, 1024, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp061_od4_s0_104 :
    pcp061_odBoxOk 4
      ⟨12543, 12671, 1024, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp061_od4_s0_105 :
    pcp061_odBoxOk 4
      ⟨12671, 12799, 1024, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp061_od4_s0_106 :
    pcp061_odBoxOk 4
      ⟨12799, 13055, 1024, 36, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp061_od4_s0_107 :
    pcp061_odBoxOk 4
      ⟨13055, 13311, 1024, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp061_od4_s0_108 :
    pcp061_odBoxOk 4
      ⟨13311, 13567, 1024, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp061_od4_s0_109 :
    pcp061_odBoxOk 4
      ⟨13567, 13823, 1024, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp061_od4_s0_110 :
    pcp061_odBoxOk 4
      ⟨13823, 14079, 1024, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp061_od4_s0_111 :
    pcp061_odBoxOk 4
      ⟨14079, 14335, 1024, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp061_od4_s0_112 :
    pcp061_odBoxOk 4
      ⟨14335, 14591, 1024, 35, 8, 0, false⟩ = true := by
  decide +kernel
theorem pcp061_od4_s0_113 :
    pcp061_odBoxOk 4
      ⟨14591, 14847, 1024, 34, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp061_od4_s0_114 :
    pcp061_odBoxOk 4
      ⟨14847, 15103, 1024, 34, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp061_od4_s0_115 :
    pcp061_odBoxOk 4
      ⟨15103, 15359, 1024, 34, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp061_od4_s0_116 :
    pcp061_odBoxOk 4
      ⟨15359, 15615, 1024, 34, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp061_od4_s0_117 :
    pcp061_odBoxOk 4
      ⟨15615, 16127, 1024, 33, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp061_od4_s0_118 :
    pcp061_odBoxOk 4
      ⟨16127, 16639, 1024, 33, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp061_od4_s0_119 :
    pcp061_odBoxOk 4
      ⟨16639, 17151, 1024, 32, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp061_od4_s0_120 :
    pcp061_odBoxOk 4
      ⟨17151, 17663, 1024, 32, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp061_od4_s0_121 :
    pcp061_odBoxOk 4
      ⟨17663, 18175, 1024, 31, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp061_od4_s0_122 :
    pcp061_odBoxOk 4
      ⟨18175, 18687, 1024, 31, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp061_od4_s0_123 :
    pcp061_odBoxOk 4
      ⟨18687, 19199, 1024, 30, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp061_od4_s0_124 :
    pcp061_odBoxOk 4
      ⟨19199, 19711, 1024, 30, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp061_od4_s0_125 :
    pcp061_odBoxOk 4
      ⟨19711, 20223, 1024, 29, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp061_od4_s0_126 :
    pcp061_odBoxOk 4
      ⟨20223, 20735, 1024, 29, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp061_od4_s0_127 :
    pcp061_odBoxOk 4
      ⟨20735, 21247, 1024, 28, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp061_od4_s0_128 :
    pcp061_odBoxOk 4
      ⟨21247, 21759, 1024, 28, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp061_od4_s0_129 :
    pcp061_odBoxOk 4
      ⟨21759, 22783, 1024, 27, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp061_od4_s0_130 :
    pcp061_odBoxOk 4
      ⟨22783, 23807, 1024, 26, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp061_od4_s0_131 :
    pcp061_odBoxOk 4
      ⟨23807, 24831, 1024, 25, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp061_od4_s0_132 :
    pcp061_odBoxOk 4
      ⟨24831, 25855, 1024, 24, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp061_od4_s0_133 :
    pcp061_odBoxOk 4
      ⟨25855, 26879, 1024, 23, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp061_od4_s0_134 :
    pcp061_odBoxOk 4
      ⟨26879, 27903, 1024, 22, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp061_od4_s0_135 :
    pcp061_odBoxOk 4
      ⟨27903, 28927, 1024, 21, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp061_od4_s0_136 :
    pcp061_odBoxOk 4
      ⟨28927, 29951, 1024, 20, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp061_od4_s0_137 :
    pcp061_odBoxOk 4
      ⟨29951, 30975, 1024, 19, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp061_od4_s0_138 :
    pcp061_odBoxOk 4
      ⟨30975, 31999, 1024, 18, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp061_od4_s0_139 :
    pcp061_odBoxOk 4
      ⟨31999, 33023, 1024, 17, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp061_od4_s0_140 :
    pcp061_odBoxOk 4
      ⟨33023, 34047, 1024, 16, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp061_od4_s0_141 :
    pcp061_odBoxOk 4
      ⟨34047, 35071, 1024, 15, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp061_od4_s0_142 :
    pcp061_odBoxOk 4
      ⟨35071, 37119, 1024, 14, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp061_od4_s0_143 :
    pcp061_odBoxOk 4
      ⟨37119, 39167, 1024, 12, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp061_od4_s0_144 :
    pcp061_odBoxOk 4
      ⟨39167, 41215, 1024, 10, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp061_od4_s0_145 :
    pcp061_odBoxOk 4
      ⟨41215, 43263, 1024, 8, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp061_od4_s0_146 :
    pcp061_odBoxOk 4
      ⟨43263, 45311, 1024, 6, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp061_od4_s0_147 :
    pcp061_odBoxOk 4
      ⟨90622, 94463, 2048, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp061_od4_s0_148 :
    pcp061_odBoxOk 4
      ⟨94463, 98304, 2048, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp061_od4_s0_boxes_c0 : List OddFastBox :=
  [⟨160, 161, 32, 43, 12, 1, true⟩, ⟨161, 163, 32, 43, 11, 1, true⟩,
   ⟨163, 165, 32, 43, 9, 1, true⟩, ⟨165, 169, 32, 43, 12, 1, true⟩,
   ⟨169, 173, 32, 43, 11, 1, true⟩, ⟨173, 177, 32, 43, 11, 1, true⟩,
   ⟨177, 179, 32, 43, 10, 1, false⟩, ⟨179, 181, 32, 43, 10, 1, false⟩,
   ⟨181, 183, 32, 43, 10, 1, false⟩, ⟨183, 185, 32, 43, 11, 1, false⟩,
   ⟨185, 187, 32, 43, 11, 1, false⟩, ⟨187, 188, 32, 43, 10, 1, false⟩,
   ⟨188, 189, 32, 43, 10, 1, false⟩, ⟨189, 190, 32, 43, 10, 1, false⟩,
   ⟨190, 191, 32, 43, 11, 1, false⟩, ⟨191, 192, 32, 43, 11, 1, false⟩,
   ⟨192, 193, 32, 42, 12, 1, false⟩, ⟨193, 194, 32, 42, 13, 1, false⟩,
   ⟨388, 389, 64, 42, 12, 1, false⟩, ⟨389, 390, 64, 42, 12, 1, false⟩,
   ⟨390, 391, 64, 42, 13, 1, false⟩, ⟨782, 783, 128, 42, 13, 1, false⟩,
   ⟨783, 784, 128, 42, 13, 1, false⟩, ⟨784, 785, 128, 42, 15, 1, false⟩,
   ⟨1570, 1571, 256, 48, 15, 1, false⟩, ⟨1571, 1572, 256, 48, 17, 1, false⟩,
   ⟨3144, 3145, 512, 48, 17, 1, false⟩, ⟨6290, 6291, 1024, 48, 17, 1, false⟩,
   ⟨6291, 6292, 1024, 48, 19, 1, false⟩, ⟨6292, 6293, 1024, 48, 18, 1, false⟩,
   ⟨6293, 6295, 1024, 48, 17, 1, false⟩, ⟨6295, 6299, 1024, 48, 17, 1, false⟩,
   ⟨6299, 6303, 1024, 48, 15, 1, false⟩, ⟨6303, 6311, 1024, 42, 15, 1, false⟩,
   ⟨6311, 6319, 1024, 42, 13, 1, false⟩, ⟨6319, 6335, 1024, 42, 15, 1, false⟩,
   ⟨6335, 6351, 1024, 42, 13, 1, false⟩, ⟨6351, 6367, 1024, 42, 12, 1, false⟩,
   ⟨6367, 6399, 1024, 42, 15, 1, false⟩, ⟨6399, 6431, 1024, 42, 12, 1, false⟩,
   ⟨6431, 6463, 1024, 42, 11, 1, false⟩, ⟨6463, 6495, 1024, 42, 11, 1, false⟩,
   ⟨6495, 6527, 1024, 42, 10, 1, false⟩, ⟨6527, 6591, 1024, 42, 12, 1, false⟩,
   ⟨6591, 6655, 1024, 42, 11, 1, false⟩, ⟨6655, 6719, 1024, 42, 10, 1, false⟩,
   ⟨6719, 6783, 1024, 42, 9, 1, false⟩, ⟨6783, 6847, 1024, 42, 9, 1, false⟩,
   ⟨6847, 6911, 1024, 42, 9, 1, false⟩, ⟨6911, 6975, 1024, 42, 9, 1, false⟩,
   ⟨6975, 7103, 1024, 42, 11, 1, false⟩, ⟨7103, 7231, 1024, 42, 10, 1, false⟩,
   ⟨7231, 7359, 1024, 41, 9, 1, false⟩, ⟨7359, 7487, 1024, 41, 9, 1, false⟩,
   ⟨7487, 7615, 1024, 41, 8, 1, false⟩, ⟨7615, 7743, 1024, 41, 8, 1, false⟩,
   ⟨7743, 7871, 1024, 41, 8, 1, false⟩, ⟨7871, 7999, 1024, 41, 8, 1, false⟩,
   ⟨7999, 8127, 1024, 41, 8, 1, false⟩, ⟨8127, 8255, 1024, 41, 8, 1, false⟩]
def pcp061_od4_s0_boxes_c1 : List OddFastBox :=
  [⟨8255, 8383, 1024, 40, 7, 1, false⟩, ⟨8383, 8511, 1024, 40, 7, 1, false⟩,
   ⟨8511, 8639, 1024, 40, 7, 1, false⟩, ⟨8639, 8767, 1024, 40, 7, 1, false⟩,
   ⟨8767, 8895, 1024, 40, 7, 1, false⟩, ⟨8895, 9023, 1024, 40, 7, 1, false⟩,
   ⟨9023, 9151, 1024, 40, 7, 1, false⟩, ⟨9151, 9279, 1024, 40, 7, 1, false⟩,
   ⟨9279, 9407, 1024, 39, 7, 1, false⟩, ⟨9407, 9535, 1024, 39, 8, 1, false⟩,
   ⟨9535, 9663, 1024, 39, 8, 1, false⟩, ⟨9663, 9791, 1024, 39, 8, 1, false⟩,
   ⟨9791, 9919, 1024, 39, 8, 1, false⟩, ⟨9919, 10047, 1024, 39, 9, 1, false⟩,
   ⟨10047, 10175, 1024, 39, 9, 1, false⟩, ⟨10175, 10303, 1024, 39, 9, 1, false⟩,
   ⟨10303, 10367, 1024, 38, 7, 1, false⟩, ⟨10367, 10431, 1024, 38, 8, 1, false⟩,
   ⟨10431, 10495, 1024, 38, 8, 1, false⟩, ⟨10495, 10559, 1024, 38, 8, 1, false⟩,
   ⟨10559, 10623, 1024, 38, 8, 1, false⟩, ⟨10623, 10687, 1024, 38, 9, 1, false⟩,
   ⟨10687, 10751, 1024, 38, 9, 1, false⟩, ⟨10751, 10815, 1024, 38, 9, 1, false⟩,
   ⟨10815, 10879, 1024, 38, 9, 1, false⟩, ⟨10879, 10943, 1024, 38, 9, 1, false⟩,
   ⟨10943, 11007, 1024, 38, 9, 1, false⟩, ⟨11007, 11071, 1024, 38, 9, 1, false⟩,
   ⟨11071, 11135, 1024, 38, 9, 1, false⟩, ⟨11135, 11199, 1024, 38, 9, 1, false⟩,
   ⟨11199, 11263, 1024, 38, 9, 1, false⟩, ⟨11263, 11327, 1024, 38, 9, 1, false⟩,
   ⟨11327, 11391, 1024, 37, 9, 1, false⟩, ⟨11391, 11455, 1024, 37, 8, 1, false⟩,
   ⟨11455, 11519, 1024, 37, 8, 1, false⟩, ⟨11519, 11583, 1024, 37, 8, 1, false⟩,
   ⟨11583, 11647, 1024, 37, 7, 1, false⟩, ⟨11647, 11775, 1024, 37, 10, 1, false⟩,
   ⟨11775, 11903, 1024, 37, 9, 1, false⟩, ⟨11903, 12031, 1024, 37, 8, 1, false⟩,
   ⟨12031, 12159, 1024, 37, 7, 1, false⟩, ⟨12159, 12287, 1024, 37, 7, 1, false⟩,
   ⟨12287, 12415, 1024, 37, 7, 1, false⟩, ⟨12415, 12543, 1024, 36, 7, 1, false⟩,
   ⟨12543, 12671, 1024, 36, 6, 1, false⟩, ⟨12671, 12799, 1024, 36, 6, 1, false⟩,
   ⟨12799, 13055, 1024, 36, 9, 1, false⟩, ⟨13055, 13311, 1024, 36, 7, 1, false⟩,
   ⟨13311, 13567, 1024, 36, 7, 1, false⟩, ⟨13567, 13823, 1024, 35, 6, 1, false⟩,
   ⟨13823, 14079, 1024, 35, 6, 1, false⟩, ⟨14079, 14335, 1024, 35, 6, 1, false⟩,
   ⟨14335, 14591, 1024, 35, 8, 0, false⟩, ⟨14591, 14847, 1024, 34, 6, 0, false⟩,
   ⟨14847, 15103, 1024, 34, 6, 0, false⟩, ⟨15103, 15359, 1024, 34, 5, 0, false⟩,
   ⟨15359, 15615, 1024, 34, 5, 0, false⟩, ⟨15615, 16127, 1024, 33, 7, 1, false⟩,
   ⟨16127, 16639, 1024, 33, 7, 0, false⟩, ⟨16639, 17151, 1024, 32, 6, 0, false⟩]
def pcp061_od4_s0_boxes_c2 : List OddFastBox :=
  [⟨17151, 17663, 1024, 32, 5, 0, false⟩, ⟨17663, 18175, 1024, 31, 5, 0, false⟩,
   ⟨18175, 18687, 1024, 31, 5, 0, false⟩, ⟨18687, 19199, 1024, 30, 5, 0, false⟩,
   ⟨19199, 19711, 1024, 30, 5, 0, false⟩, ⟨19711, 20223, 1024, 29, 5, 0, false⟩,
   ⟨20223, 20735, 1024, 29, 5, 0, false⟩, ⟨20735, 21247, 1024, 28, 4, 0, false⟩,
   ⟨21247, 21759, 1024, 28, 4, 0, false⟩, ⟨21759, 22783, 1024, 27, 7, 0, false⟩,
   ⟨22783, 23807, 1024, 26, 6, 0, false⟩, ⟨23807, 24831, 1024, 25, 5, 0, false⟩,
   ⟨24831, 25855, 1024, 24, 5, 0, false⟩, ⟨25855, 26879, 1024, 23, 5, 0, false⟩,
   ⟨26879, 27903, 1024, 22, 5, 0, false⟩, ⟨27903, 28927, 1024, 21, 5, 0, false⟩,
   ⟨28927, 29951, 1024, 20, 5, 0, false⟩, ⟨29951, 30975, 1024, 19, 4, 0, false⟩,
   ⟨30975, 31999, 1024, 18, 4, 0, false⟩, ⟨31999, 33023, 1024, 17, 4, 0, false⟩,
   ⟨33023, 34047, 1024, 16, 4, 0, false⟩, ⟨34047, 35071, 1024, 15, 4, 0, false⟩,
   ⟨35071, 37119, 1024, 14, 7, 0, false⟩, ⟨37119, 39167, 1024, 12, 6, 0, false⟩,
   ⟨39167, 41215, 1024, 10, 5, 0, false⟩, ⟨41215, 43263, 1024, 8, 5, 0, false⟩,
   ⟨43263, 45311, 1024, 6, 5, 0, false⟩, ⟨90622, 94463, 2048, 4, 4, 0, false⟩,
   ⟨94463, 98304, 2048, 2, 2, 0, false⟩]
def pcp061_od4_s0_boxes : List OddFastBox :=
  pcp061_od4_s0_boxes_c0 ++ pcp061_od4_s0_boxes_c1 ++ pcp061_od4_s0_boxes_c2
private theorem pcp061_od4_s0_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp061_pPos pcp061_pNeg pcp061_pPosCol pcp061_pNegCol
      5177 5184 13998 13999 10000 4 48 1 98304 2048
      8255 1024 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp061_pPos pcp061_pNeg pcp061_pPosCol pcp061_pNegCol
      5177 5184 13998 13999 10000 4 48 1 98304 2048
      160 32 (pcp061_od4_s0_boxes_c0 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp061_od4_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp061_od4_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp061_od4_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp061_od4_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp061_od4_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp061_od4_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp061_od4_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp061_od4_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp061_od4_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp061_od4_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp061_od4_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp061_od4_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp061_od4_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp061_od4_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp061_od4_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp061_od4_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp061_od4_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp061_od4_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp061_od4_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp061_od4_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp061_od4_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp061_od4_s0_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp061_od4_s0_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp061_od4_s0_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp061_od4_s0_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp061_od4_s0_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp061_od4_s0_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp061_od4_s0_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp061_od4_s0_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp061_od4_s0_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp061_od4_s0_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp061_od4_s0_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp061_od4_s0_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp061_od4_s0_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp061_od4_s0_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp061_od4_s0_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp061_od4_s0_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp061_od4_s0_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp061_od4_s0_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp061_od4_s0_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp061_od4_s0_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp061_od4_s0_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp061_od4_s0_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp061_od4_s0_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp061_od4_s0_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp061_od4_s0_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp061_od4_s0_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp061_od4_s0_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp061_od4_s0_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp061_od4_s0_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp061_od4_s0_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp061_od4_s0_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp061_od4_s0_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp061_od4_s0_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp061_od4_s0_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp061_od4_s0_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp061_od4_s0_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp061_od4_s0_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp061_od4_s0_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp061_od4_s0_59 <|
  hr
private theorem pcp061_od4_s0_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp061_pPos pcp061_pNeg pcp061_pPosCol pcp061_pNegCol
      5177 5184 13998 13999 10000 4 48 1 98304 2048
      17151 1024 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp061_pPos pcp061_pNeg pcp061_pPosCol pcp061_pNegCol
      5177 5184 13998 13999 10000 4 48 1 98304 2048
      8255 1024 (pcp061_od4_s0_boxes_c1 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp061_od4_s0_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp061_od4_s0_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp061_od4_s0_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp061_od4_s0_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp061_od4_s0_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp061_od4_s0_65 <|
  checkOddSegFast_cons (by decide) (by decide) pcp061_od4_s0_66 <|
  checkOddSegFast_cons (by decide) (by decide) pcp061_od4_s0_67 <|
  checkOddSegFast_cons (by decide) (by decide) pcp061_od4_s0_68 <|
  checkOddSegFast_cons (by decide) (by decide) pcp061_od4_s0_69 <|
  checkOddSegFast_cons (by decide) (by decide) pcp061_od4_s0_70 <|
  checkOddSegFast_cons (by decide) (by decide) pcp061_od4_s0_71 <|
  checkOddSegFast_cons (by decide) (by decide) pcp061_od4_s0_72 <|
  checkOddSegFast_cons (by decide) (by decide) pcp061_od4_s0_73 <|
  checkOddSegFast_cons (by decide) (by decide) pcp061_od4_s0_74 <|
  checkOddSegFast_cons (by decide) (by decide) pcp061_od4_s0_75 <|
  checkOddSegFast_cons (by decide) (by decide) pcp061_od4_s0_76 <|
  checkOddSegFast_cons (by decide) (by decide) pcp061_od4_s0_77 <|
  checkOddSegFast_cons (by decide) (by decide) pcp061_od4_s0_78 <|
  checkOddSegFast_cons (by decide) (by decide) pcp061_od4_s0_79 <|
  checkOddSegFast_cons (by decide) (by decide) pcp061_od4_s0_80 <|
  checkOddSegFast_cons (by decide) (by decide) pcp061_od4_s0_81 <|
  checkOddSegFast_cons (by decide) (by decide) pcp061_od4_s0_82 <|
  checkOddSegFast_cons (by decide) (by decide) pcp061_od4_s0_83 <|
  checkOddSegFast_cons (by decide) (by decide) pcp061_od4_s0_84 <|
  checkOddSegFast_cons (by decide) (by decide) pcp061_od4_s0_85 <|
  checkOddSegFast_cons (by decide) (by decide) pcp061_od4_s0_86 <|
  checkOddSegFast_cons (by decide) (by decide) pcp061_od4_s0_87 <|
  checkOddSegFast_cons (by decide) (by decide) pcp061_od4_s0_88 <|
  checkOddSegFast_cons (by decide) (by decide) pcp061_od4_s0_89 <|
  checkOddSegFast_cons (by decide) (by decide) pcp061_od4_s0_90 <|
  checkOddSegFast_cons (by decide) (by decide) pcp061_od4_s0_91 <|
  checkOddSegFast_cons (by decide) (by decide) pcp061_od4_s0_92 <|
  checkOddSegFast_cons (by decide) (by decide) pcp061_od4_s0_93 <|
  checkOddSegFast_cons (by decide) (by decide) pcp061_od4_s0_94 <|
  checkOddSegFast_cons (by decide) (by decide) pcp061_od4_s0_95 <|
  checkOddSegFast_cons (by decide) (by decide) pcp061_od4_s0_96 <|
  checkOddSegFast_cons (by decide) (by decide) pcp061_od4_s0_97 <|
  checkOddSegFast_cons (by decide) (by decide) pcp061_od4_s0_98 <|
  checkOddSegFast_cons (by decide) (by decide) pcp061_od4_s0_99 <|
  checkOddSegFast_cons (by decide) (by decide) pcp061_od4_s0_100 <|
  checkOddSegFast_cons (by decide) (by decide) pcp061_od4_s0_101 <|
  checkOddSegFast_cons (by decide) (by decide) pcp061_od4_s0_102 <|
  checkOddSegFast_cons (by decide) (by decide) pcp061_od4_s0_103 <|
  checkOddSegFast_cons (by decide) (by decide) pcp061_od4_s0_104 <|
  checkOddSegFast_cons (by decide) (by decide) pcp061_od4_s0_105 <|
  checkOddSegFast_cons (by decide) (by decide) pcp061_od4_s0_106 <|
  checkOddSegFast_cons (by decide) (by decide) pcp061_od4_s0_107 <|
  checkOddSegFast_cons (by decide) (by decide) pcp061_od4_s0_108 <|
  checkOddSegFast_cons (by decide) (by decide) pcp061_od4_s0_109 <|
  checkOddSegFast_cons (by decide) (by decide) pcp061_od4_s0_110 <|
  checkOddSegFast_cons (by decide) (by decide) pcp061_od4_s0_111 <|
  checkOddSegFast_cons (by decide) (by decide) pcp061_od4_s0_112 <|
  checkOddSegFast_cons (by decide) (by decide) pcp061_od4_s0_113 <|
  checkOddSegFast_cons (by decide) (by decide) pcp061_od4_s0_114 <|
  checkOddSegFast_cons (by decide) (by decide) pcp061_od4_s0_115 <|
  checkOddSegFast_cons (by decide) (by decide) pcp061_od4_s0_116 <|
  checkOddSegFast_cons (by decide) (by decide) pcp061_od4_s0_117 <|
  checkOddSegFast_cons (by decide) (by decide) pcp061_od4_s0_118 <|
  checkOddSegFast_cons (by decide) (by decide) pcp061_od4_s0_119 <|
  hr
private theorem pcp061_od4_s0_ok_last :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp061_pPos pcp061_pNeg pcp061_pPosCol pcp061_pNegCol
      5177 5184 13998 13999 10000 4 48 1 98304 2048
      17151 1024 pcp061_od4_s0_boxes_c2 = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp061_od4_s0_120 <|
  checkOddSegFast_cons (by decide) (by decide) pcp061_od4_s0_121 <|
  checkOddSegFast_cons (by decide) (by decide) pcp061_od4_s0_122 <|
  checkOddSegFast_cons (by decide) (by decide) pcp061_od4_s0_123 <|
  checkOddSegFast_cons (by decide) (by decide) pcp061_od4_s0_124 <|
  checkOddSegFast_cons (by decide) (by decide) pcp061_od4_s0_125 <|
  checkOddSegFast_cons (by decide) (by decide) pcp061_od4_s0_126 <|
  checkOddSegFast_cons (by decide) (by decide) pcp061_od4_s0_127 <|
  checkOddSegFast_cons (by decide) (by decide) pcp061_od4_s0_128 <|
  checkOddSegFast_cons (by decide) (by decide) pcp061_od4_s0_129 <|
  checkOddSegFast_cons (by decide) (by decide) pcp061_od4_s0_130 <|
  checkOddSegFast_cons (by decide) (by decide) pcp061_od4_s0_131 <|
  checkOddSegFast_cons (by decide) (by decide) pcp061_od4_s0_132 <|
  checkOddSegFast_cons (by decide) (by decide) pcp061_od4_s0_133 <|
  checkOddSegFast_cons (by decide) (by decide) pcp061_od4_s0_134 <|
  checkOddSegFast_cons (by decide) (by decide) pcp061_od4_s0_135 <|
  checkOddSegFast_cons (by decide) (by decide) pcp061_od4_s0_136 <|
  checkOddSegFast_cons (by decide) (by decide) pcp061_od4_s0_137 <|
  checkOddSegFast_cons (by decide) (by decide) pcp061_od4_s0_138 <|
  checkOddSegFast_cons (by decide) (by decide) pcp061_od4_s0_139 <|
  checkOddSegFast_cons (by decide) (by decide) pcp061_od4_s0_140 <|
  checkOddSegFast_cons (by decide) (by decide) pcp061_od4_s0_141 <|
  checkOddSegFast_cons (by decide) (by decide) pcp061_od4_s0_142 <|
  checkOddSegFast_cons (by decide) (by decide) pcp061_od4_s0_143 <|
  checkOddSegFast_cons (by decide) (by decide) pcp061_od4_s0_144 <|
  checkOddSegFast_cons (by decide) (by decide) pcp061_od4_s0_145 <|
  checkOddSegFast_cons (by decide) (by decide) pcp061_od4_s0_146 <|
  checkOddSegFast_cons (by decide) (by decide) pcp061_od4_s0_147 <|
  checkOddSegFast_cons (by decide) (by decide) pcp061_od4_s0_148 <|
  checkOddSegFast_nil (by decide)
theorem pcp061_od4_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp061_pPos pcp061_pNeg pcp061_pPosCol pcp061_pNegCol
      5177 5184 13998 13999 10000 4 48 1 98304 2048
      160 32 pcp061_od4_s0_boxes = true :=
  pcp061_od4_s0_ok_s0 <|
  pcp061_od4_s0_ok_s1 <|
  pcp061_od4_s0_ok_last

theorem pcp061_od4_s0 :
    OnRect 5177 5184 13998 13999 10000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp061_alpha 48 1 4
        160 32 98304 2048) :=
  pcp061_oddSeg 4 160 32 (by decide) 98304 2048 (by decide)
    pcp061_od4_s0_boxes rfl pcp061_od4_s0_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
