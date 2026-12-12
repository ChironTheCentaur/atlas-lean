/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS66Core

/-!
# Single Spin Chunk 2 for `[0.51680, 0.51700] x [1.41, inf)` (`P46-C2b-7`)

Even spins `ℓ ∈ [6..6]` for `ltS66` (`Λ = 15`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem ltS66_sp6_0 :
    ltS66_boxOk 6 ⟨896, 897, 128, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp6_1 :
    ltS66_boxOk 6 ⟨1794, 1795, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp6_2 :
    ltS66_boxOk 6 ⟨1795, 1796, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp6_3 :
    ltS66_boxOk 6 ⟨1796, 1797, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp6_4 :
    ltS66_boxOk 6 ⟨1797, 1798, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp6_5 :
    ltS66_boxOk 6 ⟨1798, 1799, 256, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp6_6 :
    ltS66_boxOk 6 ⟨3598, 3599, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp6_7 :
    ltS66_boxOk 6 ⟨3599, 3600, 512, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp6_8 :
    ltS66_boxOk 6 ⟨3600, 3601, 512, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp6_9 :
    ltS66_boxOk 6 ⟨3601, 3602, 512, 27, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp6_10 :
    ltS66_boxOk 6 ⟨7204, 7205, 1024, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp6_11 :
    ltS66_boxOk 6 ⟨7205, 7206, 1024, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp6_12 :
    ltS66_boxOk 6 ⟨7206, 7207, 1024, 27, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp6_13 :
    ltS66_boxOk 6 ⟨7207, 7208, 1024, 27, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp6_14 :
    ltS66_boxOk 6 ⟨7208, 7209, 1024, 27, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp6_15 :
    ltS66_boxOk 6 ⟨7209, 7210, 1024, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp6_16 :
    ltS66_boxOk 6 ⟨7210, 7211, 1024, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp6_17 :
    ltS66_boxOk 6 ⟨7211, 7213, 1024, 27, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp6_18 :
    ltS66_boxOk 6 ⟨7213, 7215, 1024, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp6_19 :
    ltS66_boxOk 6 ⟨7215, 7217, 1024, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp6_20 :
    ltS66_boxOk 6 ⟨7217, 7219, 1024, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp6_21 :
    ltS66_boxOk 6 ⟨7219, 7223, 1024, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp6_22 :
    ltS66_boxOk 6 ⟨7223, 7227, 1024, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp6_23 :
    ltS66_boxOk 6 ⟨7227, 7231, 1024, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp6_24 :
    ltS66_boxOk 6 ⟨7231, 7235, 1024, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp6_25 :
    ltS66_boxOk 6 ⟨7235, 7239, 1024, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp6_26 :
    ltS66_boxOk 6 ⟨7239, 7247, 1024, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp6_27 :
    ltS66_boxOk 6 ⟨7247, 7255, 1024, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp6_28 :
    ltS66_boxOk 6 ⟨7255, 7263, 1024, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp6_29 :
    ltS66_boxOk 6 ⟨7263, 7271, 1024, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp6_30 :
    ltS66_boxOk 6 ⟨7271, 7279, 1024, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp6_31 :
    ltS66_boxOk 6 ⟨7279, 7287, 1024, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp6_32 :
    ltS66_boxOk 6 ⟨7287, 7295, 1024, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp6_33 :
    ltS66_boxOk 6 ⟨7295, 7303, 1024, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp6_34 :
    ltS66_boxOk 6 ⟨7303, 7319, 1024, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp6_35 :
    ltS66_boxOk 6 ⟨7319, 7335, 1024, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp6_36 :
    ltS66_boxOk 6 ⟨7335, 7351, 1024, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp6_37 :
    ltS66_boxOk 6 ⟨7351, 7367, 1024, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp6_38 :
    ltS66_boxOk 6 ⟨7367, 7383, 1024, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp6_39 :
    ltS66_boxOk 6 ⟨7383, 7399, 1024, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp6_40 :
    ltS66_boxOk 6 ⟨7399, 7415, 1024, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp6_41 :
    ltS66_boxOk 6 ⟨7415, 7431, 1024, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp6_42 :
    ltS66_boxOk 6 ⟨7431, 7447, 1024, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp6_43 :
    ltS66_boxOk 6 ⟨7447, 7463, 1024, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp6_44 :
    ltS66_boxOk 6 ⟨7463, 7479, 1024, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp6_45 :
    ltS66_boxOk 6 ⟨7479, 7495, 1024, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp6_46 :
    ltS66_boxOk 6 ⟨7495, 7511, 1024, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp6_47 :
    ltS66_boxOk 6 ⟨7511, 7543, 1024, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp6_48 :
    ltS66_boxOk 6 ⟨7543, 7575, 1024, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp6_49 :
    ltS66_boxOk 6 ⟨7575, 7607, 1024, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp6_50 :
    ltS66_boxOk 6 ⟨7607, 7639, 1024, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp6_51 :
    ltS66_boxOk 6 ⟨7639, 7671, 1024, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp6_52 :
    ltS66_boxOk 6 ⟨7671, 7703, 1024, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp6_53 :
    ltS66_boxOk 6 ⟨7703, 7735, 1024, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp6_54 :
    ltS66_boxOk 6 ⟨7735, 7767, 1024, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp6_55 :
    ltS66_boxOk 6 ⟨7767, 7799, 1024, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp6_56 :
    ltS66_boxOk 6 ⟨7799, 7831, 1024, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp6_57 :
    ltS66_boxOk 6 ⟨7831, 7863, 1024, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp6_58 :
    ltS66_boxOk 6 ⟨7863, 7895, 1024, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp6_59 :
    ltS66_boxOk 6 ⟨7895, 7927, 1024, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp6_60 :
    ltS66_boxOk 6 ⟨7927, 7959, 1024, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp6_61 :
    ltS66_boxOk 6 ⟨7959, 7991, 1024, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp6_62 :
    ltS66_boxOk 6 ⟨7991, 8023, 1024, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp6_63 :
    ltS66_boxOk 6 ⟨8023, 8055, 1024, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp6_64 :
    ltS66_boxOk 6 ⟨8055, 8087, 1024, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp6_65 :
    ltS66_boxOk 6 ⟨8087, 8119, 1024, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp6_66 :
    ltS66_boxOk 6 ⟨8119, 8151, 1024, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp6_67 :
    ltS66_boxOk 6 ⟨8151, 8183, 1024, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp6_68 :
    ltS66_boxOk 6 ⟨8183, 8215, 1024, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp6_69 :
    ltS66_boxOk 6 ⟨8215, 8247, 1024, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp6_70 :
    ltS66_boxOk 6 ⟨8247, 8279, 1024, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp6_71 :
    ltS66_boxOk 6 ⟨8279, 8311, 1024, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp6_72 :
    ltS66_boxOk 6 ⟨8311, 8343, 1024, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp6_73 :
    ltS66_boxOk 6 ⟨8343, 8375, 1024, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp6_74 :
    ltS66_boxOk 6 ⟨8375, 8407, 1024, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp6_75 :
    ltS66_boxOk 6 ⟨8407, 8439, 1024, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp6_76 :
    ltS66_boxOk 6 ⟨8439, 8471, 1024, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp6_77 :
    ltS66_boxOk 6 ⟨8471, 8503, 1024, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp6_78 :
    ltS66_boxOk 6 ⟨8503, 8535, 1024, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp6_79 :
    ltS66_boxOk 6 ⟨8535, 8567, 1024, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp6_80 :
    ltS66_boxOk 6 ⟨8567, 8599, 1024, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp6_81 :
    ltS66_boxOk 6 ⟨8599, 8631, 1024, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp6_82 :
    ltS66_boxOk 6 ⟨8631, 8663, 1024, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp6_83 :
    ltS66_boxOk 6 ⟨8663, 8695, 1024, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp6_84 :
    ltS66_boxOk 6 ⟨8695, 8727, 1024, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp6_85 :
    ltS66_boxOk 6 ⟨8727, 8759, 1024, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp6_86 :
    ltS66_boxOk 6 ⟨8759, 8791, 1024, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp6_87 :
    ltS66_boxOk 6 ⟨8791, 8823, 1024, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp6_88 :
    ltS66_boxOk 6 ⟨8823, 8855, 1024, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp6_89 :
    ltS66_boxOk 6 ⟨8855, 8887, 1024, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp6_90 :
    ltS66_boxOk 6 ⟨8887, 8919, 1024, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp6_91 :
    ltS66_boxOk 6 ⟨8919, 8951, 1024, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp6_92 :
    ltS66_boxOk 6 ⟨8951, 8983, 1024, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp6_93 :
    ltS66_boxOk 6 ⟨8983, 9015, 1024, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp6_94 :
    ltS66_boxOk 6 ⟨9015, 9047, 1024, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp6_95 :
    ltS66_boxOk 6 ⟨9047, 9079, 1024, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp6_96 :
    ltS66_boxOk 6 ⟨9079, 9111, 1024, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp6_97 :
    ltS66_boxOk 6 ⟨9111, 9143, 1024, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp6_98 :
    ltS66_boxOk 6 ⟨9143, 9175, 1024, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp6_99 :
    ltS66_boxOk 6 ⟨9175, 9207, 1024, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp6_100 :
    ltS66_boxOk 6 ⟨9207, 9239, 1024, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp6_101 :
    ltS66_boxOk 6 ⟨9239, 9271, 1024, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp6_102 :
    ltS66_boxOk 6 ⟨9271, 9303, 1024, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp6_103 :
    ltS66_boxOk 6 ⟨9303, 9335, 1024, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp6_104 :
    ltS66_boxOk 6 ⟨9335, 9367, 1024, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp6_105 :
    ltS66_boxOk 6 ⟨9367, 9399, 1024, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp6_106 :
    ltS66_boxOk 6 ⟨9399, 9431, 1024, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp6_107 :
    ltS66_boxOk 6 ⟨9431, 9463, 1024, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp6_108 :
    ltS66_boxOk 6 ⟨9463, 9495, 1024, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp6_109 :
    ltS66_boxOk 6 ⟨9495, 9527, 1024, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp6_110 :
    ltS66_boxOk 6 ⟨9527, 9559, 1024, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp6_111 :
    ltS66_boxOk 6 ⟨9559, 9591, 1024, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp6_112 :
    ltS66_boxOk 6 ⟨9591, 9623, 1024, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp6_113 :
    ltS66_boxOk 6 ⟨9623, 9639, 1024, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp6_114 :
    ltS66_boxOk 6 ⟨9639, 9655, 1024, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp6_115 :
    ltS66_boxOk 6 ⟨9655, 9671, 1024, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp6_116 :
    ltS66_boxOk 6 ⟨9671, 9687, 1024, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp6_117 :
    ltS66_boxOk 6 ⟨9687, 9703, 1024, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp6_118 :
    ltS66_boxOk 6 ⟨9703, 9719, 1024, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp6_119 :
    ltS66_boxOk 6 ⟨9719, 9735, 1024, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp6_120 :
    ltS66_boxOk 6 ⟨9735, 9751, 1024, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp6_121 :
    ltS66_boxOk 6 ⟨9751, 9767, 1024, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp6_122 :
    ltS66_boxOk 6 ⟨9767, 9783, 1024, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp6_123 :
    ltS66_boxOk 6 ⟨9783, 9799, 1024, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp6_124 :
    ltS66_boxOk 6 ⟨9799, 9815, 1024, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp6_125 :
    ltS66_boxOk 6 ⟨9815, 9831, 1024, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp6_126 :
    ltS66_boxOk 6 ⟨9831, 9847, 1024, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp6_127 :
    ltS66_boxOk 6 ⟨9847, 9863, 1024, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp6_128 :
    ltS66_boxOk 6 ⟨9863, 9879, 1024, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp6_129 :
    ltS66_boxOk 6 ⟨9879, 9887, 1024, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp6_130 :
    ltS66_boxOk 6 ⟨9887, 9895, 1024, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp6_131 :
    ltS66_boxOk 6 ⟨9895, 9903, 1024, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp6_132 :
    ltS66_boxOk 6 ⟨9903, 9911, 1024, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp6_133 :
    ltS66_boxOk 6 ⟨9911, 9919, 1024, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp6_134 :
    ltS66_boxOk 6 ⟨9919, 9927, 1024, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp6_135 :
    ltS66_boxOk 6 ⟨9927, 9935, 1024, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp6_136 :
    ltS66_boxOk 6 ⟨9935, 9943, 1024, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp6_137 :
    ltS66_boxOk 6 ⟨9943, 9951, 1024, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp6_138 :
    ltS66_boxOk 6 ⟨9951, 9959, 1024, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp6_139 :
    ltS66_boxOk 6 ⟨9959, 9967, 1024, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp6_140 :
    ltS66_boxOk 6 ⟨9967, 9975, 1024, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp6_141 :
    ltS66_boxOk 6 ⟨9975, 9983, 1024, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp6_142 :
    ltS66_boxOk 6 ⟨9983, 9991, 1024, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp6_143 :
    ltS66_boxOk 6 ⟨9991, 9999, 1024, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp6_144 :
    ltS66_boxOk 6 ⟨9999, 10007, 1024, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp6_145 :
    ltS66_boxOk 6 ⟨10007, 10015, 1024, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp6_146 :
    ltS66_boxOk 6 ⟨10015, 10023, 1024, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp6_147 :
    ltS66_boxOk 6 ⟨10023, 10031, 1024, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp6_148 :
    ltS66_boxOk 6 ⟨10031, 10039, 1024, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp6_149 :
    ltS66_boxOk 6 ⟨10039, 10047, 1024, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp6_150 :
    ltS66_boxOk 6 ⟨10047, 10055, 1024, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp6_151 :
    ltS66_boxOk 6 ⟨10055, 10063, 1024, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp6_152 :
    ltS66_boxOk 6 ⟨10063, 10071, 1024, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp6_153 :
    ltS66_boxOk 6 ⟨10071, 10079, 1024, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp6_154 :
    ltS66_boxOk 6 ⟨10079, 10087, 1024, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp6_155 :
    ltS66_boxOk 6 ⟨10087, 10095, 1024, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp6_156 :
    ltS66_boxOk 6 ⟨10095, 10103, 1024, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp6_157 :
    ltS66_boxOk 6 ⟨10103, 10119, 1024, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp6_158 :
    ltS66_boxOk 6 ⟨10119, 10135, 1024, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp6_159 :
    ltS66_boxOk 6 ⟨10135, 10151, 1024, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp6_160 :
    ltS66_boxOk 6 ⟨10151, 10167, 1024, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp6_161 :
    ltS66_boxOk 6 ⟨10167, 10183, 1024, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp6_162 :
    ltS66_boxOk 6 ⟨10183, 10199, 1024, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp6_163 :
    ltS66_boxOk 6 ⟨10199, 10215, 1024, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp6_164 :
    ltS66_boxOk 6 ⟨10215, 10231, 1024, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp6_165 :
    ltS66_boxOk 6 ⟨10231, 10247, 1024, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp6_166 :
    ltS66_boxOk 6 ⟨10247, 10263, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp6_167 :
    ltS66_boxOk 6 ⟨10263, 10279, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp6_168 :
    ltS66_boxOk 6 ⟨10279, 10295, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp6_169 :
    ltS66_boxOk 6 ⟨10295, 10311, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp6_170 :
    ltS66_boxOk 6 ⟨10311, 10343, 1024, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp6_171 :
    ltS66_boxOk 6 ⟨10343, 10375, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp6_172 :
    ltS66_boxOk 6 ⟨10375, 10407, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp6_173 :
    ltS66_boxOk 6 ⟨10407, 10439, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp6_174 :
    ltS66_boxOk 6 ⟨10439, 10471, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp6_175 :
    ltS66_boxOk 6 ⟨10471, 10503, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp6_176 :
    ltS66_boxOk 6 ⟨10503, 10535, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp6_177 :
    ltS66_boxOk 6 ⟨10535, 10567, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp6_178 :
    ltS66_boxOk 6 ⟨10567, 10599, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp6_179 :
    ltS66_boxOk 6 ⟨10599, 10631, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp6_180 :
    ltS66_boxOk 6 ⟨10631, 10663, 1024, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp6_181 :
    ltS66_boxOk 6 ⟨10663, 10695, 1024, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp6_182 :
    ltS66_boxOk 6 ⟨10695, 10727, 1024, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp6_183 :
    ltS66_boxOk 6 ⟨10727, 10759, 1024, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp6_184 :
    ltS66_boxOk 6 ⟨10759, 10791, 1024, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp6_185 :
    ltS66_boxOk 6 ⟨10791, 10823, 1024, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp6_186 :
    ltS66_boxOk 6 ⟨10823, 10887, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp6_187 :
    ltS66_boxOk 6 ⟨10887, 10951, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp6_188 :
    ltS66_boxOk 6 ⟨10951, 11015, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp6_189 :
    ltS66_boxOk 6 ⟨11015, 11079, 1024, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp6_190 :
    ltS66_boxOk 6 ⟨11079, 11143, 1024, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp6_191 :
    ltS66_boxOk 6 ⟨11143, 11207, 1024, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp6_192 :
    ltS66_boxOk 6 ⟨11207, 11271, 1024, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp6_193 :
    ltS66_boxOk 6 ⟨11271, 11335, 1024, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp6_194 :
    ltS66_boxOk 6 ⟨11335, 11399, 1024, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp6_195 :
    ltS66_boxOk 6 ⟨11399, 11463, 1024, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp6_196 :
    ltS66_boxOk 6 ⟨11463, 11527, 1024, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp6_197 :
    ltS66_boxOk 6 ⟨11527, 11591, 1024, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp6_198 :
    ltS66_boxOk 6 ⟨11591, 11655, 1024, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp6_199 :
    ltS66_boxOk 6 ⟨11655, 11719, 1024, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp6_200 :
    ltS66_boxOk 6 ⟨11719, 11783, 1024, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp6_201 :
    ltS66_boxOk 6 ⟨11783, 11847, 1024, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp6_202 :
    ltS66_boxOk 6 ⟨11847, 11911, 1024, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp6_203 :
    ltS66_boxOk 6 ⟨11911, 12039, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp6_204 :
    ltS66_boxOk 6 ⟨12039, 12167, 1024, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp6_205 :
    ltS66_boxOk 6 ⟨12167, 12295, 1024, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp6_206 :
    ltS66_boxOk 6 ⟨12295, 12423, 1024, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp6_207 :
    ltS66_boxOk 6 ⟨12423, 12551, 1024, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp6_208 :
    ltS66_boxOk 6 ⟨12551, 12679, 1024, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp6_209 :
    ltS66_boxOk 6 ⟨12679, 12807, 1024, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp6_210 :
    ltS66_boxOk 6 ⟨12807, 12935, 1024, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp6_211 :
    ltS66_boxOk 6 ⟨12935, 13063, 1024, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp6_212 :
    ltS66_boxOk 6 ⟨13063, 13191, 1024, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp6_213 :
    ltS66_boxOk 6 ⟨13191, 13319, 1024, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp6_214 :
    ltS66_boxOk 6 ⟨13319, 13447, 1024, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp6_215 :
    ltS66_boxOk 6 ⟨13447, 13575, 1024, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp6_216 :
    ltS66_boxOk 6 ⟨13575, 13703, 1024, 24, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp6_217 :
    ltS66_boxOk 6 ⟨13703, 13831, 1024, 24, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp6_218 :
    ltS66_boxOk 6 ⟨13831, 13959, 1024, 24, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp6_219 :
    ltS66_boxOk 6 ⟨13959, 14087, 1024, 24, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp6_220 :
    ltS66_boxOk 6 ⟨14087, 14343, 1024, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp6_221 :
    ltS66_boxOk 6 ⟨14343, 14599, 1024, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp6_222 :
    ltS66_boxOk 6 ⟨14599, 14855, 1024, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp6_223 :
    ltS66_boxOk 6 ⟨14855, 15111, 1024, 23, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp6_224 :
    ltS66_boxOk 6 ⟨15111, 15367, 1024, 23, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp6_225 :
    ltS66_boxOk 6 ⟨15367, 15623, 1024, 23, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp6_226 :
    ltS66_boxOk 6 ⟨15623, 15879, 1024, 23, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp6_227 :
    ltS66_boxOk 6 ⟨15879, 16135, 1024, 23, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp6_228 :
    ltS66_boxOk 6 ⟨16135, 16391, 1024, 23, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp6_229 :
    ltS66_boxOk 6 ⟨16391, 16647, 1024, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp6_230 :
    ltS66_boxOk 6 ⟨16647, 16903, 1024, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp6_231 :
    ltS66_boxOk 6 ⟨16903, 17159, 1024, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp6_232 :
    ltS66_boxOk 6 ⟨17159, 17415, 1024, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp6_233 :
    ltS66_boxOk 6 ⟨17415, 17671, 1024, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp6_234 :
    ltS66_boxOk 6 ⟨17671, 17927, 1024, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp6_235 :
    ltS66_boxOk 6 ⟨17927, 18183, 1024, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp6_236 :
    ltS66_boxOk 6 ⟨18183, 18695, 1024, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp6_237 :
    ltS66_boxOk 6 ⟨18695, 19207, 1024, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp6_238 :
    ltS66_boxOk 6 ⟨19207, 19719, 1024, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp6_239 :
    ltS66_boxOk 6 ⟨19719, 20231, 1024, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp6_240 :
    ltS66_boxOk 6 ⟨20231, 20743, 1024, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp6_241 :
    ltS66_boxOk 6 ⟨20743, 21255, 1024, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp6_242 :
    ltS66_boxOk 6 ⟨21255, 21767, 1024, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp6_243 :
    ltS66_boxOk 6 ⟨21767, 22279, 1024, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp6_244 :
    ltS66_boxOk 6 ⟨22279, 22791, 1024, 20, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp6_245 :
    ltS66_boxOk 6 ⟨22791, 23303, 1024, 19, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp6_246 :
    ltS66_boxOk 6 ⟨23303, 23815, 1024, 19, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp6_247 :
    ltS66_boxOk 6 ⟨23815, 24327, 1024, 19, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp6_248 :
    ltS66_boxOk 6 ⟨24327, 24839, 1024, 19, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp6_249 :
    ltS66_boxOk 6 ⟨24839, 25351, 1024, 18, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp6_250 :
    ltS66_boxOk 6 ⟨25351, 25863, 1024, 18, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp6_251 :
    ltS66_boxOk 6 ⟨25863, 26887, 1024, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp6_252 :
    ltS66_boxOk 6 ⟨26887, 27911, 1024, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp6_253 :
    ltS66_boxOk 6 ⟨27911, 28935, 1024, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp6_254 :
    ltS66_boxOk 6 ⟨28935, 29959, 1024, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp6_255 :
    ltS66_boxOk 6 ⟨29959, 30983, 1024, 16, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp6_256 :
    ltS66_boxOk 6 ⟨30983, 32007, 1024, 15, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp6_257 :
    ltS66_boxOk 6 ⟨32007, 33031, 1024, 15, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp6_258 :
    ltS66_boxOk 6 ⟨33031, 34055, 1024, 14, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp6_259 :
    ltS66_boxOk 6 ⟨34055, 35079, 1024, 14, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp6_260 :
    ltS66_boxOk 6 ⟨35079, 36103, 1024, 13, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp6_261 :
    ltS66_boxOk 6 ⟨36103, 37127, 1024, 13, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp6_262 :
    ltS66_boxOk 6 ⟨37127, 38151, 1024, 12, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp6_263 :
    ltS66_boxOk 6 ⟨38151, 39175, 1024, 12, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp6_264 :
    ltS66_boxOk 6 ⟨39175, 40199, 1024, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp6_265 :
    ltS66_boxOk 6 ⟨40199, 42247, 1024, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp6_266 :
    ltS66_boxOk 6 ⟨42247, 44295, 1024, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp6_267 :
    ltS66_boxOk 6 ⟨44295, 46343, 1024, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp6_268 :
    ltS66_boxOk 6 ⟨46343, 48391, 1024, 8, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp6_269 :
    ltS66_boxOk 6 ⟨48391, 50439, 1024, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp6_270 :
    ltS66_boxOk 6 ⟨50439, 52487, 1024, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp6_271 :
    ltS66_boxOk 6 ⟨52487, 54535, 1024, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp6_272 :
    ltS66_boxOk 6 ⟨54535, 56583, 1024, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp6_273 :
    ltS66_boxOk 6 ⟨56583, 58631, 1024, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp6_274 :
    ltS66_boxOk 6 ⟨58631, 61440, 1024, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp6_ok_s0 {rest : List EvenFastBox}
    (hr : checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS66_m11 ltS66_m11Col ltS66_hsI
      6 60 1
      7927 1024 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS66_m11 ltS66_m11Col ltS66_hsI
      6 60 1
      7 1 (ltS66_sp6_boxes_c0 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp6_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp6_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp6_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp6_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp6_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp6_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp6_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp6_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp6_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp6_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp6_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp6_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp6_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp6_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp6_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp6_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp6_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp6_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp6_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp6_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp6_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp6_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp6_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp6_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp6_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp6_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp6_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp6_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp6_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp6_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp6_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp6_31 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp6_32 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp6_33 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp6_34 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp6_35 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp6_36 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp6_37 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp6_38 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp6_39 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp6_40 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp6_41 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp6_42 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp6_43 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp6_44 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp6_45 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp6_46 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp6_47 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp6_48 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp6_49 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp6_50 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp6_51 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp6_52 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp6_53 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp6_54 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp6_55 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp6_56 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp6_57 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp6_58 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp6_59 <|
  hr
private theorem ltS66_sp6_ok_s1 {rest : List EvenFastBox}
    (hr : checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS66_m11 ltS66_m11Col ltS66_hsI
      6 60 1
      9735 1024 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS66_m11 ltS66_m11Col ltS66_hsI
      6 60 1
      7927 1024 (ltS66_sp6_boxes_c1 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp6_60 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp6_61 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp6_62 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp6_63 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp6_64 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp6_65 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp6_66 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp6_67 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp6_68 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp6_69 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp6_70 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp6_71 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp6_72 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp6_73 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp6_74 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp6_75 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp6_76 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp6_77 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp6_78 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp6_79 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp6_80 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp6_81 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp6_82 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp6_83 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp6_84 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp6_85 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp6_86 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp6_87 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp6_88 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp6_89 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp6_90 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp6_91 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp6_92 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp6_93 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp6_94 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp6_95 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp6_96 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp6_97 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp6_98 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp6_99 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp6_100 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp6_101 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp6_102 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp6_103 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp6_104 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp6_105 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp6_106 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp6_107 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp6_108 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp6_109 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp6_110 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp6_111 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp6_112 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp6_113 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp6_114 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp6_115 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp6_116 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp6_117 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp6_118 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp6_119 <|
  hr
private theorem ltS66_sp6_ok_s2 {rest : List EvenFastBox}
    (hr : checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS66_m11 ltS66_m11Col ltS66_hsI
      6 60 1
      10631 1024 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS66_m11 ltS66_m11Col ltS66_hsI
      6 60 1
      9735 1024 (ltS66_sp6_boxes_c2 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp6_120 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp6_121 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp6_122 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp6_123 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp6_124 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp6_125 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp6_126 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp6_127 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp6_128 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp6_129 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp6_130 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp6_131 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp6_132 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp6_133 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp6_134 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp6_135 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp6_136 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp6_137 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp6_138 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp6_139 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp6_140 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp6_141 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp6_142 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp6_143 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp6_144 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp6_145 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp6_146 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp6_147 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp6_148 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp6_149 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp6_150 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp6_151 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp6_152 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp6_153 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp6_154 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp6_155 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp6_156 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp6_157 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp6_158 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp6_159 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp6_160 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp6_161 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp6_162 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp6_163 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp6_164 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp6_165 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp6_166 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp6_167 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp6_168 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp6_169 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp6_170 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp6_171 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp6_172 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp6_173 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp6_174 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp6_175 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp6_176 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp6_177 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp6_178 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp6_179 <|
  hr
private theorem ltS66_sp6_ok_s3 {rest : List EvenFastBox}
    (hr : checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS66_m11 ltS66_m11Col ltS66_hsI
      6 60 1
      20231 1024 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS66_m11 ltS66_m11Col ltS66_hsI
      6 60 1
      10631 1024 (ltS66_sp6_boxes_c3 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp6_180 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp6_181 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp6_182 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp6_183 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp6_184 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp6_185 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp6_186 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp6_187 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp6_188 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp6_189 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp6_190 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp6_191 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp6_192 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp6_193 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp6_194 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp6_195 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp6_196 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp6_197 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp6_198 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp6_199 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp6_200 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp6_201 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp6_202 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp6_203 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp6_204 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp6_205 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp6_206 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp6_207 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp6_208 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp6_209 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp6_210 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp6_211 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp6_212 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp6_213 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp6_214 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp6_215 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp6_216 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp6_217 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp6_218 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp6_219 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp6_220 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp6_221 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp6_222 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp6_223 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp6_224 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp6_225 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp6_226 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp6_227 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp6_228 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp6_229 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp6_230 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp6_231 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp6_232 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp6_233 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp6_234 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp6_235 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp6_236 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp6_237 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp6_238 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp6_239 <|
  hr
private theorem ltS66_sp6_ok_last :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS66_m11 ltS66_m11Col ltS66_hsI
      6 60 1
      20231 1024 ltS66_sp6_boxes_c4 = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp6_240 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp6_241 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp6_242 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp6_243 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp6_244 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp6_245 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp6_246 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp6_247 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp6_248 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp6_249 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp6_250 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp6_251 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp6_252 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp6_253 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp6_254 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp6_255 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp6_256 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp6_257 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp6_258 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp6_259 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp6_260 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp6_261 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp6_262 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp6_263 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp6_264 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp6_265 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp6_266 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp6_267 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp6_268 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp6_269 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp6_270 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp6_271 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp6_272 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp6_273 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp6_274 <|
  checkSingleSpinBoxesFast_nil (by decide)
theorem ltS66_sp6_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS66_m11 ltS66_m11Col ltS66_hsI
      6 60 1
      7 1 ltS66_sp6_boxes = true :=
  ltS66_sp6_ok_s0 <|
  ltS66_sp6_ok_s1 <|
  ltS66_sp6_ok_s2 <|
  ltS66_sp6_ok_s3 <|
  ltS66_sp6_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
