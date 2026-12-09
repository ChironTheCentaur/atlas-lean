/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS66Core

/-!
# Single Spin Chunk 3 for `[0.51680, 0.51700] x [1.41, inf)` (`P46-C2b-7`)

Even spins `ℓ ∈ [8..8]` for `ltS66` (`Λ = 15`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem ltS66_sp8_0 :
    ltS66_boxOk 8 ⟨9216, 9217, 1024, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp8_1 :
    ltS66_boxOk 8 ⟨9217, 9219, 1024, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp8_2 :
    ltS66_boxOk 8 ⟨9219, 9223, 1024, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp8_3 :
    ltS66_boxOk 8 ⟨9223, 9227, 1024, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp8_4 :
    ltS66_boxOk 8 ⟨9227, 9235, 1024, 26, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp8_5 :
    ltS66_boxOk 8 ⟨9235, 9243, 1024, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp8_6 :
    ltS66_boxOk 8 ⟨9243, 9251, 1024, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp8_7 :
    ltS66_boxOk 8 ⟨9251, 9259, 1024, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp8_8 :
    ltS66_boxOk 8 ⟨9259, 9267, 1024, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp8_9 :
    ltS66_boxOk 8 ⟨9267, 9275, 1024, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp8_10 :
    ltS66_boxOk 8 ⟨9275, 9283, 1024, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp8_11 :
    ltS66_boxOk 8 ⟨9283, 9291, 1024, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp8_12 :
    ltS66_boxOk 8 ⟨9291, 9307, 1024, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp8_13 :
    ltS66_boxOk 8 ⟨9307, 9323, 1024, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp8_14 :
    ltS66_boxOk 8 ⟨9323, 9339, 1024, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp8_15 :
    ltS66_boxOk 8 ⟨9339, 9355, 1024, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp8_16 :
    ltS66_boxOk 8 ⟨9355, 9371, 1024, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp8_17 :
    ltS66_boxOk 8 ⟨9371, 9387, 1024, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp8_18 :
    ltS66_boxOk 8 ⟨9387, 9403, 1024, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp8_19 :
    ltS66_boxOk 8 ⟨9403, 9419, 1024, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp8_20 :
    ltS66_boxOk 8 ⟨9419, 9435, 1024, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp8_21 :
    ltS66_boxOk 8 ⟨9435, 9451, 1024, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp8_22 :
    ltS66_boxOk 8 ⟨9451, 9467, 1024, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp8_23 :
    ltS66_boxOk 8 ⟨9467, 9483, 1024, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp8_24 :
    ltS66_boxOk 8 ⟨9483, 9499, 1024, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp8_25 :
    ltS66_boxOk 8 ⟨9499, 9515, 1024, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp8_26 :
    ltS66_boxOk 8 ⟨9515, 9531, 1024, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp8_27 :
    ltS66_boxOk 8 ⟨9531, 9547, 1024, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp8_28 :
    ltS66_boxOk 8 ⟨9547, 9579, 1024, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp8_29 :
    ltS66_boxOk 8 ⟨9579, 9611, 1024, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp8_30 :
    ltS66_boxOk 8 ⟨9611, 9643, 1024, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp8_31 :
    ltS66_boxOk 8 ⟨9643, 9675, 1024, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp8_32 :
    ltS66_boxOk 8 ⟨9675, 9707, 1024, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp8_33 :
    ltS66_boxOk 8 ⟨9707, 9739, 1024, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp8_34 :
    ltS66_boxOk 8 ⟨9739, 9771, 1024, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp8_35 :
    ltS66_boxOk 8 ⟨9771, 9803, 1024, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp8_36 :
    ltS66_boxOk 8 ⟨9803, 9835, 1024, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp8_37 :
    ltS66_boxOk 8 ⟨9835, 9867, 1024, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp8_38 :
    ltS66_boxOk 8 ⟨9867, 9899, 1024, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp8_39 :
    ltS66_boxOk 8 ⟨9899, 9931, 1024, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp8_40 :
    ltS66_boxOk 8 ⟨9931, 9963, 1024, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp8_41 :
    ltS66_boxOk 8 ⟨9963, 9995, 1024, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp8_42 :
    ltS66_boxOk 8 ⟨9995, 10027, 1024, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp8_43 :
    ltS66_boxOk 8 ⟨10027, 10059, 1024, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp8_44 :
    ltS66_boxOk 8 ⟨10059, 10091, 1024, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp8_45 :
    ltS66_boxOk 8 ⟨10091, 10123, 1024, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp8_46 :
    ltS66_boxOk 8 ⟨10123, 10155, 1024, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp8_47 :
    ltS66_boxOk 8 ⟨10155, 10187, 1024, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp8_48 :
    ltS66_boxOk 8 ⟨10187, 10219, 1024, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp8_49 :
    ltS66_boxOk 8 ⟨10219, 10251, 1024, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp8_50 :
    ltS66_boxOk 8 ⟨10251, 10283, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp8_51 :
    ltS66_boxOk 8 ⟨10283, 10315, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp8_52 :
    ltS66_boxOk 8 ⟨10315, 10347, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp8_53 :
    ltS66_boxOk 8 ⟨10347, 10379, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp8_54 :
    ltS66_boxOk 8 ⟨10379, 10411, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp8_55 :
    ltS66_boxOk 8 ⟨10411, 10443, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp8_56 :
    ltS66_boxOk 8 ⟨10443, 10475, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp8_57 :
    ltS66_boxOk 8 ⟨10475, 10507, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp8_58 :
    ltS66_boxOk 8 ⟨10507, 10539, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp8_59 :
    ltS66_boxOk 8 ⟨10539, 10571, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp8_60 :
    ltS66_boxOk 8 ⟨10571, 10603, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp8_61 :
    ltS66_boxOk 8 ⟨10603, 10635, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp8_62 :
    ltS66_boxOk 8 ⟨10635, 10667, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp8_63 :
    ltS66_boxOk 8 ⟨10667, 10699, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp8_64 :
    ltS66_boxOk 8 ⟨10699, 10731, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp8_65 :
    ltS66_boxOk 8 ⟨10731, 10763, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp8_66 :
    ltS66_boxOk 8 ⟨10763, 10795, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp8_67 :
    ltS66_boxOk 8 ⟨10795, 10811, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp8_68 :
    ltS66_boxOk 8 ⟨10811, 10827, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp8_69 :
    ltS66_boxOk 8 ⟨10827, 10843, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp8_70 :
    ltS66_boxOk 8 ⟨10843, 10859, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp8_71 :
    ltS66_boxOk 8 ⟨10859, 10875, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp8_72 :
    ltS66_boxOk 8 ⟨10875, 10891, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp8_73 :
    ltS66_boxOk 8 ⟨10891, 10907, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp8_74 :
    ltS66_boxOk 8 ⟨10907, 10923, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp8_75 :
    ltS66_boxOk 8 ⟨10923, 10939, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp8_76 :
    ltS66_boxOk 8 ⟨10939, 10955, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp8_77 :
    ltS66_boxOk 8 ⟨10955, 10971, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp8_78 :
    ltS66_boxOk 8 ⟨10971, 10987, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp8_79 :
    ltS66_boxOk 8 ⟨10987, 11003, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp8_80 :
    ltS66_boxOk 8 ⟨11003, 11019, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp8_81 :
    ltS66_boxOk 8 ⟨11019, 11035, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp8_82 :
    ltS66_boxOk 8 ⟨11035, 11051, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp8_83 :
    ltS66_boxOk 8 ⟨11051, 11067, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp8_84 :
    ltS66_boxOk 8 ⟨11067, 11083, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp8_85 :
    ltS66_boxOk 8 ⟨11083, 11099, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp8_86 :
    ltS66_boxOk 8 ⟨11099, 11115, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp8_87 :
    ltS66_boxOk 8 ⟨11115, 11131, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp8_88 :
    ltS66_boxOk 8 ⟨11131, 11139, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp8_89 :
    ltS66_boxOk 8 ⟨11139, 11147, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp8_90 :
    ltS66_boxOk 8 ⟨11147, 11155, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp8_91 :
    ltS66_boxOk 8 ⟨11155, 11163, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp8_92 :
    ltS66_boxOk 8 ⟨11163, 11171, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp8_93 :
    ltS66_boxOk 8 ⟨11171, 11179, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp8_94 :
    ltS66_boxOk 8 ⟨11179, 11187, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp8_95 :
    ltS66_boxOk 8 ⟨11187, 11195, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp8_96 :
    ltS66_boxOk 8 ⟨11195, 11203, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp8_97 :
    ltS66_boxOk 8 ⟨11203, 11211, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp8_98 :
    ltS66_boxOk 8 ⟨11211, 11219, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp8_99 :
    ltS66_boxOk 8 ⟨11219, 11227, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp8_100 :
    ltS66_boxOk 8 ⟨11227, 11235, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp8_101 :
    ltS66_boxOk 8 ⟨11235, 11243, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp8_102 :
    ltS66_boxOk 8 ⟨11243, 11251, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp8_103 :
    ltS66_boxOk 8 ⟨11251, 11259, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp8_104 :
    ltS66_boxOk 8 ⟨11259, 11267, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp8_105 :
    ltS66_boxOk 8 ⟨11267, 11275, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp8_106 :
    ltS66_boxOk 8 ⟨11275, 11283, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp8_107 :
    ltS66_boxOk 8 ⟨11283, 11291, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp8_108 :
    ltS66_boxOk 8 ⟨11291, 11299, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp8_109 :
    ltS66_boxOk 8 ⟨11299, 11307, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp8_110 :
    ltS66_boxOk 8 ⟨11307, 11315, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp8_111 :
    ltS66_boxOk 8 ⟨11315, 11323, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp8_112 :
    ltS66_boxOk 8 ⟨11323, 11331, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp8_113 :
    ltS66_boxOk 8 ⟨11331, 11339, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp8_114 :
    ltS66_boxOk 8 ⟨11339, 11347, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp8_115 :
    ltS66_boxOk 8 ⟨11347, 11355, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp8_116 :
    ltS66_boxOk 8 ⟨11355, 11363, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp8_117 :
    ltS66_boxOk 8 ⟨11363, 11371, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp8_118 :
    ltS66_boxOk 8 ⟨11371, 11379, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp8_119 :
    ltS66_boxOk 8 ⟨11379, 11395, 1024, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp8_120 :
    ltS66_boxOk 8 ⟨11395, 11411, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp8_121 :
    ltS66_boxOk 8 ⟨11411, 11427, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp8_122 :
    ltS66_boxOk 8 ⟨11427, 11443, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp8_123 :
    ltS66_boxOk 8 ⟨11443, 11459, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp8_124 :
    ltS66_boxOk 8 ⟨11459, 11475, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp8_125 :
    ltS66_boxOk 8 ⟨11475, 11491, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp8_126 :
    ltS66_boxOk 8 ⟨11491, 11507, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp8_127 :
    ltS66_boxOk 8 ⟨11507, 11523, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp8_128 :
    ltS66_boxOk 8 ⟨11523, 11539, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp8_129 :
    ltS66_boxOk 8 ⟨11539, 11555, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp8_130 :
    ltS66_boxOk 8 ⟨11555, 11571, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp8_131 :
    ltS66_boxOk 8 ⟨11571, 11587, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp8_132 :
    ltS66_boxOk 8 ⟨11587, 11603, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp8_133 :
    ltS66_boxOk 8 ⟨11603, 11635, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp8_134 :
    ltS66_boxOk 8 ⟨11635, 11667, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp8_135 :
    ltS66_boxOk 8 ⟨11667, 11699, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp8_136 :
    ltS66_boxOk 8 ⟨11699, 11731, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp8_137 :
    ltS66_boxOk 8 ⟨11731, 11763, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp8_138 :
    ltS66_boxOk 8 ⟨11763, 11795, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp8_139 :
    ltS66_boxOk 8 ⟨11795, 11827, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp8_140 :
    ltS66_boxOk 8 ⟨11827, 11859, 1024, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp8_141 :
    ltS66_boxOk 8 ⟨11859, 11891, 1024, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp8_142 :
    ltS66_boxOk 8 ⟨11891, 11923, 1024, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp8_143 :
    ltS66_boxOk 8 ⟨11923, 11955, 1024, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp8_144 :
    ltS66_boxOk 8 ⟨11955, 11987, 1024, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp8_145 :
    ltS66_boxOk 8 ⟨11987, 12019, 1024, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp8_146 :
    ltS66_boxOk 8 ⟨12019, 12051, 1024, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp8_147 :
    ltS66_boxOk 8 ⟨12051, 12083, 1024, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp8_148 :
    ltS66_boxOk 8 ⟨12083, 12147, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp8_149 :
    ltS66_boxOk 8 ⟨12147, 12211, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp8_150 :
    ltS66_boxOk 8 ⟨12211, 12275, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp8_151 :
    ltS66_boxOk 8 ⟨12275, 12339, 1024, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp8_152 :
    ltS66_boxOk 8 ⟨12339, 12403, 1024, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp8_153 :
    ltS66_boxOk 8 ⟨12403, 12467, 1024, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp8_154 :
    ltS66_boxOk 8 ⟨12467, 12531, 1024, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp8_155 :
    ltS66_boxOk 8 ⟨12531, 12595, 1024, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp8_156 :
    ltS66_boxOk 8 ⟨12595, 12659, 1024, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp8_157 :
    ltS66_boxOk 8 ⟨12659, 12723, 1024, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp8_158 :
    ltS66_boxOk 8 ⟨12723, 12787, 1024, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp8_159 :
    ltS66_boxOk 8 ⟨12787, 12851, 1024, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp8_160 :
    ltS66_boxOk 8 ⟨12851, 12915, 1024, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp8_161 :
    ltS66_boxOk 8 ⟨12915, 12979, 1024, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp8_162 :
    ltS66_boxOk 8 ⟨12979, 13043, 1024, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp8_163 :
    ltS66_boxOk 8 ⟨13043, 13107, 1024, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp8_164 :
    ltS66_boxOk 8 ⟨13107, 13171, 1024, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp8_165 :
    ltS66_boxOk 8 ⟨13171, 13299, 1024, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp8_166 :
    ltS66_boxOk 8 ⟨13299, 13427, 1024, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp8_167 :
    ltS66_boxOk 8 ⟨13427, 13555, 1024, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp8_168 :
    ltS66_boxOk 8 ⟨13555, 13683, 1024, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp8_169 :
    ltS66_boxOk 8 ⟨13683, 13811, 1024, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp8_170 :
    ltS66_boxOk 8 ⟨13811, 13939, 1024, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp8_171 :
    ltS66_boxOk 8 ⟨13939, 14067, 1024, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp8_172 :
    ltS66_boxOk 8 ⟨14067, 14195, 1024, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp8_173 :
    ltS66_boxOk 8 ⟨14195, 14323, 1024, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp8_174 :
    ltS66_boxOk 8 ⟨14323, 14451, 1024, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp8_175 :
    ltS66_boxOk 8 ⟨14451, 14579, 1024, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp8_176 :
    ltS66_boxOk 8 ⟨14579, 14707, 1024, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp8_177 :
    ltS66_boxOk 8 ⟨14707, 14835, 1024, 23, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp8_178 :
    ltS66_boxOk 8 ⟨14835, 14963, 1024, 23, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp8_179 :
    ltS66_boxOk 8 ⟨14963, 15091, 1024, 23, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp8_180 :
    ltS66_boxOk 8 ⟨15091, 15219, 1024, 23, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp8_181 :
    ltS66_boxOk 8 ⟨15219, 15475, 1024, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp8_182 :
    ltS66_boxOk 8 ⟨15475, 15731, 1024, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp8_183 :
    ltS66_boxOk 8 ⟨15731, 15987, 1024, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp8_184 :
    ltS66_boxOk 8 ⟨15987, 16243, 1024, 23, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp8_185 :
    ltS66_boxOk 8 ⟨16243, 16499, 1024, 23, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp8_186 :
    ltS66_boxOk 8 ⟨16499, 16755, 1024, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp8_187 :
    ltS66_boxOk 8 ⟨16755, 17011, 1024, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp8_188 :
    ltS66_boxOk 8 ⟨17011, 17267, 1024, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp8_189 :
    ltS66_boxOk 8 ⟨17267, 17523, 1024, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp8_190 :
    ltS66_boxOk 8 ⟨17523, 17779, 1024, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp8_191 :
    ltS66_boxOk 8 ⟨17779, 18035, 1024, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp8_192 :
    ltS66_boxOk 8 ⟨18035, 18291, 1024, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp8_193 :
    ltS66_boxOk 8 ⟨18291, 18547, 1024, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp8_194 :
    ltS66_boxOk 8 ⟨18547, 18803, 1024, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp8_195 :
    ltS66_boxOk 8 ⟨18803, 19059, 1024, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp8_196 :
    ltS66_boxOk 8 ⟨19059, 19571, 1024, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp8_197 :
    ltS66_boxOk 8 ⟨19571, 20083, 1024, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp8_198 :
    ltS66_boxOk 8 ⟨20083, 20595, 1024, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp8_199 :
    ltS66_boxOk 8 ⟨20595, 21107, 1024, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp8_200 :
    ltS66_boxOk 8 ⟨21107, 21619, 1024, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp8_201 :
    ltS66_boxOk 8 ⟨21619, 22131, 1024, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp8_202 :
    ltS66_boxOk 8 ⟨22131, 22643, 1024, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp8_203 :
    ltS66_boxOk 8 ⟨22643, 23155, 1024, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp8_204 :
    ltS66_boxOk 8 ⟨23155, 23667, 1024, 19, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp8_205 :
    ltS66_boxOk 8 ⟨23667, 24179, 1024, 19, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp8_206 :
    ltS66_boxOk 8 ⟨24179, 24691, 1024, 19, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp8_207 :
    ltS66_boxOk 8 ⟨24691, 25203, 1024, 18, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp8_208 :
    ltS66_boxOk 8 ⟨25203, 25715, 1024, 18, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp8_209 :
    ltS66_boxOk 8 ⟨25715, 26227, 1024, 18, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp8_210 :
    ltS66_boxOk 8 ⟨26227, 27251, 1024, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp8_211 :
    ltS66_boxOk 8 ⟨27251, 28275, 1024, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp8_212 :
    ltS66_boxOk 8 ⟨28275, 29299, 1024, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp8_213 :
    ltS66_boxOk 8 ⟨29299, 30323, 1024, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp8_214 :
    ltS66_boxOk 8 ⟨30323, 31347, 1024, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp8_215 :
    ltS66_boxOk 8 ⟨31347, 32371, 1024, 15, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp8_216 :
    ltS66_boxOk 8 ⟨32371, 33395, 1024, 15, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp8_217 :
    ltS66_boxOk 8 ⟨33395, 34419, 1024, 14, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp8_218 :
    ltS66_boxOk 8 ⟨34419, 35443, 1024, 14, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp8_219 :
    ltS66_boxOk 8 ⟨35443, 36467, 1024, 13, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp8_220 :
    ltS66_boxOk 8 ⟨36467, 37491, 1024, 13, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp8_221 :
    ltS66_boxOk 8 ⟨37491, 38515, 1024, 12, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp8_222 :
    ltS66_boxOk 8 ⟨38515, 39539, 1024, 12, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp8_223 :
    ltS66_boxOk 8 ⟨39539, 40563, 1024, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp8_224 :
    ltS66_boxOk 8 ⟨40563, 42611, 1024, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp8_225 :
    ltS66_boxOk 8 ⟨42611, 44659, 1024, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp8_226 :
    ltS66_boxOk 8 ⟨44659, 46707, 1024, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp8_227 :
    ltS66_boxOk 8 ⟨46707, 48755, 1024, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp8_228 :
    ltS66_boxOk 8 ⟨48755, 50803, 1024, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp8_229 :
    ltS66_boxOk 8 ⟨50803, 52851, 1024, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp8_230 :
    ltS66_boxOk 8 ⟨52851, 54899, 1024, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp8_231 :
    ltS66_boxOk 8 ⟨54899, 56947, 1024, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp8_232 :
    ltS66_boxOk 8 ⟨56947, 58995, 1024, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp8_233 :
    ltS66_boxOk 8 ⟨58995, 61440, 1024, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp8_ok_s0 {rest : List EvenFastBox}
    (hr : checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS66_m11 ltS66_m11Col ltS66_hsI
      8 60 1
      10571 1024 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS66_m11 ltS66_m11Col ltS66_hsI
      8 60 1
      9 1 (ltS66_sp8_boxes_c0 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp8_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp8_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp8_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp8_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp8_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp8_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp8_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp8_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp8_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp8_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp8_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp8_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp8_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp8_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp8_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp8_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp8_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp8_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp8_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp8_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp8_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp8_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp8_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp8_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp8_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp8_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp8_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp8_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp8_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp8_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp8_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp8_31 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp8_32 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp8_33 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp8_34 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp8_35 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp8_36 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp8_37 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp8_38 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp8_39 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp8_40 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp8_41 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp8_42 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp8_43 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp8_44 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp8_45 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp8_46 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp8_47 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp8_48 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp8_49 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp8_50 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp8_51 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp8_52 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp8_53 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp8_54 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp8_55 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp8_56 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp8_57 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp8_58 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp8_59 <|
  hr
private theorem ltS66_sp8_ok_s1 {rest : List EvenFastBox}
    (hr : checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS66_m11 ltS66_m11Col ltS66_hsI
      8 60 1
      11395 1024 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS66_m11 ltS66_m11Col ltS66_hsI
      8 60 1
      10571 1024 (ltS66_sp8_boxes_c1 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp8_60 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp8_61 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp8_62 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp8_63 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp8_64 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp8_65 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp8_66 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp8_67 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp8_68 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp8_69 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp8_70 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp8_71 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp8_72 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp8_73 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp8_74 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp8_75 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp8_76 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp8_77 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp8_78 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp8_79 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp8_80 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp8_81 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp8_82 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp8_83 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp8_84 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp8_85 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp8_86 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp8_87 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp8_88 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp8_89 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp8_90 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp8_91 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp8_92 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp8_93 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp8_94 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp8_95 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp8_96 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp8_97 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp8_98 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp8_99 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp8_100 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp8_101 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp8_102 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp8_103 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp8_104 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp8_105 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp8_106 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp8_107 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp8_108 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp8_109 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp8_110 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp8_111 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp8_112 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp8_113 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp8_114 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp8_115 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp8_116 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp8_117 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp8_118 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp8_119 <|
  hr
private theorem ltS66_sp8_ok_s2 {rest : List EvenFastBox}
    (hr : checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS66_m11 ltS66_m11Col ltS66_hsI
      8 60 1
      15091 1024 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS66_m11 ltS66_m11Col ltS66_hsI
      8 60 1
      11395 1024 (ltS66_sp8_boxes_c2 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp8_120 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp8_121 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp8_122 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp8_123 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp8_124 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp8_125 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp8_126 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp8_127 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp8_128 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp8_129 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp8_130 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp8_131 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp8_132 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp8_133 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp8_134 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp8_135 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp8_136 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp8_137 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp8_138 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp8_139 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp8_140 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp8_141 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp8_142 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp8_143 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp8_144 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp8_145 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp8_146 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp8_147 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp8_148 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp8_149 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp8_150 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp8_151 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp8_152 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp8_153 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp8_154 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp8_155 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp8_156 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp8_157 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp8_158 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp8_159 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp8_160 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp8_161 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp8_162 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp8_163 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp8_164 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp8_165 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp8_166 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp8_167 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp8_168 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp8_169 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp8_170 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp8_171 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp8_172 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp8_173 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp8_174 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp8_175 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp8_176 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp8_177 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp8_178 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp8_179 <|
  hr
private theorem ltS66_sp8_ok_last :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS66_m11 ltS66_m11Col ltS66_hsI
      8 60 1
      15091 1024 ltS66_sp8_boxes_c3 = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp8_180 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp8_181 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp8_182 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp8_183 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp8_184 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp8_185 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp8_186 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp8_187 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp8_188 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp8_189 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp8_190 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp8_191 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp8_192 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp8_193 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp8_194 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp8_195 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp8_196 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp8_197 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp8_198 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp8_199 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp8_200 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp8_201 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp8_202 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp8_203 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp8_204 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp8_205 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp8_206 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp8_207 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp8_208 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp8_209 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp8_210 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp8_211 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp8_212 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp8_213 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp8_214 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp8_215 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp8_216 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp8_217 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp8_218 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp8_219 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp8_220 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp8_221 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp8_222 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp8_223 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp8_224 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp8_225 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp8_226 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp8_227 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp8_228 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp8_229 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp8_230 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp8_231 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp8_232 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp8_233 <|
  checkSingleSpinBoxesFast_nil (by decide)
theorem ltS66_sp8_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS66_m11 ltS66_m11Col ltS66_hsI
      8 60 1
      9 1 ltS66_sp8_boxes = true :=
  ltS66_sp8_ok_s0 <|
  ltS66_sp8_ok_s1 <|
  ltS66_sp8_ok_s2 <|
  ltS66_sp8_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
