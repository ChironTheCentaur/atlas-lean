/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T07P03bbbaCore

/-!
# Mixed Odd Chunk 3 for `[0.51675,0.516875]x[1.39725,1.3975]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [3..3]` for `m9t07p_03bbba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9t07p_03bbba_od3_0 :
    m9t07p_03bbba_odBoxOk 3
      ⟨128, 129, 32, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od3_1 :
    m9t07p_03bbba_odBoxOk 3
      ⟨129, 130, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od3_2 :
    m9t07p_03bbba_odBoxOk 3
      ⟨130, 131, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od3_3 :
    m9t07p_03bbba_odBoxOk 3
      ⟨131, 133, 32, 44, 13, 4, true⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od3_4 :
    m9t07p_03bbba_odBoxOk 3
      ⟨133, 135, 32, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od3_5 :
    m9t07p_03bbba_odBoxOk 3
      ⟨135, 137, 32, 44, 13, 4, true⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od3_6 :
    m9t07p_03bbba_odBoxOk 3
      ⟨137, 138, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od3_7 :
    m9t07p_03bbba_odBoxOk 3
      ⟨138, 139, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od3_8 :
    m9t07p_03bbba_odBoxOk 3
      ⟨139, 140, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od3_9 :
    m9t07p_03bbba_odBoxOk 3
      ⟨140, 141, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od3_10 :
    m9t07p_03bbba_odBoxOk 3
      ⟨141, 142, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od3_11 :
    m9t07p_03bbba_odBoxOk 3
      ⟨142, 143, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od3_12 :
    m9t07p_03bbba_odBoxOk 3
      ⟨143, 144, 32, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od3_13 :
    m9t07p_03bbba_odBoxOk 3
      ⟨288, 289, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od3_14 :
    m9t07p_03bbba_odBoxOk 3
      ⟨289, 290, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od3_15 :
    m9t07p_03bbba_odBoxOk 3
      ⟨290, 291, 64, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od3_16 :
    m9t07p_03bbba_odBoxOk 3
      ⟨582, 583, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od3_17 :
    m9t07p_03bbba_odBoxOk 3
      ⟨583, 584, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od3_18 :
    m9t07p_03bbba_odBoxOk 3
      ⟨584, 585, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od3_19 :
    m9t07p_03bbba_odBoxOk 3
      ⟨585, 586, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od3_20 :
    m9t07p_03bbba_odBoxOk 3
      ⟨586, 587, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od3_21 :
    m9t07p_03bbba_odBoxOk 3
      ⟨587, 588, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od3_22 :
    m9t07p_03bbba_odBoxOk 3
      ⟨588, 589, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od3_23 :
    m9t07p_03bbba_odBoxOk 3
      ⟨589, 590, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od3_24 :
    m9t07p_03bbba_odBoxOk 3
      ⟨590, 591, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od3_25 :
    m9t07p_03bbba_odBoxOk 3
      ⟨591, 592, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od3_26 :
    m9t07p_03bbba_odBoxOk 3
      ⟨592, 593, 128, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od3_27 :
    m9t07p_03bbba_odBoxOk 3
      ⟨593, 594, 128, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od3_28 :
    m9t07p_03bbba_odBoxOk 3
      ⟨594, 595, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od3_29 :
    m9t07p_03bbba_odBoxOk 3
      ⟨595, 596, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od3_30 :
    m9t07p_03bbba_odBoxOk 3
      ⟨596, 597, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od3_31 :
    m9t07p_03bbba_odBoxOk 3
      ⟨597, 598, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od3_32 :
    m9t07p_03bbba_odBoxOk 3
      ⟨598, 599, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od3_33 :
    m9t07p_03bbba_odBoxOk 3
      ⟨599, 600, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od3_34 :
    m9t07p_03bbba_odBoxOk 3
      ⟨600, 601, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od3_35 :
    m9t07p_03bbba_odBoxOk 3
      ⟨601, 603, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od3_36 :
    m9t07p_03bbba_odBoxOk 3
      ⟨603, 605, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od3_37 :
    m9t07p_03bbba_odBoxOk 3
      ⟨605, 607, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od3_38 :
    m9t07p_03bbba_odBoxOk 3
      ⟨607, 609, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od3_39 :
    m9t07p_03bbba_odBoxOk 3
      ⟨609, 611, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od3_40 :
    m9t07p_03bbba_odBoxOk 3
      ⟨611, 613, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od3_41 :
    m9t07p_03bbba_odBoxOk 3
      ⟨613, 615, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od3_42 :
    m9t07p_03bbba_odBoxOk 3
      ⟨615, 619, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od3_43 :
    m9t07p_03bbba_odBoxOk 3
      ⟨619, 623, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od3_44 :
    m9t07p_03bbba_odBoxOk 3
      ⟨623, 627, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od3_45 :
    m9t07p_03bbba_odBoxOk 3
      ⟨627, 631, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od3_46 :
    m9t07p_03bbba_odBoxOk 3
      ⟨631, 635, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od3_47 :
    m9t07p_03bbba_odBoxOk 3
      ⟨635, 639, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od3_48 :
    m9t07p_03bbba_odBoxOk 3
      ⟨639, 643, 128, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od3_49 :
    m9t07p_03bbba_odBoxOk 3
      ⟨643, 647, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od3_50 :
    m9t07p_03bbba_odBoxOk 3
      ⟨647, 655, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od3_51 :
    m9t07p_03bbba_odBoxOk 3
      ⟨655, 663, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od3_52 :
    m9t07p_03bbba_odBoxOk 3
      ⟨663, 671, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od3_53 :
    m9t07p_03bbba_odBoxOk 3
      ⟨671, 679, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od3_54 :
    m9t07p_03bbba_odBoxOk 3
      ⟨679, 687, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od3_55 :
    m9t07p_03bbba_odBoxOk 3
      ⟨687, 695, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od3_56 :
    m9t07p_03bbba_odBoxOk 3
      ⟨695, 703, 128, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od3_57 :
    m9t07p_03bbba_odBoxOk 3
      ⟨703, 711, 128, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od3_58 :
    m9t07p_03bbba_odBoxOk 3
      ⟨711, 719, 128, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od3_59 :
    m9t07p_03bbba_odBoxOk 3
      ⟨719, 727, 128, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od3_60 :
    m9t07p_03bbba_odBoxOk 3
      ⟨727, 735, 128, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od3_61 :
    m9t07p_03bbba_odBoxOk 3
      ⟨735, 751, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od3_62 :
    m9t07p_03bbba_odBoxOk 3
      ⟨751, 767, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od3_63 :
    m9t07p_03bbba_odBoxOk 3
      ⟨767, 783, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od3_64 :
    m9t07p_03bbba_odBoxOk 3
      ⟨783, 799, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od3_65 :
    m9t07p_03bbba_odBoxOk 3
      ⟨799, 815, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od3_66 :
    m9t07p_03bbba_odBoxOk 3
      ⟨815, 831, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od3_67 :
    m9t07p_03bbba_odBoxOk 3
      ⟨831, 847, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od3_68 :
    m9t07p_03bbba_odBoxOk 3
      ⟨847, 863, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od3_69 :
    m9t07p_03bbba_odBoxOk 3
      ⟨863, 879, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od3_70 :
    m9t07p_03bbba_odBoxOk 3
      ⟨879, 895, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od3_71 :
    m9t07p_03bbba_odBoxOk 3
      ⟨895, 911, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od3_72 :
    m9t07p_03bbba_odBoxOk 3
      ⟨911, 927, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od3_73 :
    m9t07p_03bbba_odBoxOk 3
      ⟨927, 943, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od3_74 :
    m9t07p_03bbba_odBoxOk 3
      ⟨943, 959, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od3_75 :
    m9t07p_03bbba_odBoxOk 3
      ⟨959, 975, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od3_76 :
    m9t07p_03bbba_odBoxOk 3
      ⟨975, 991, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od3_77 :
    m9t07p_03bbba_odBoxOk 3
      ⟨991, 1007, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od3_78 :
    m9t07p_03bbba_odBoxOk 3
      ⟨1007, 1023, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od3_79 :
    m9t07p_03bbba_odBoxOk 3
      ⟨1023, 1039, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od3_80 :
    m9t07p_03bbba_odBoxOk 3
      ⟨1039, 1055, 128, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od3_81 :
    m9t07p_03bbba_odBoxOk 3
      ⟨1055, 1063, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od3_82 :
    m9t07p_03bbba_odBoxOk 3
      ⟨1063, 1071, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od3_83 :
    m9t07p_03bbba_odBoxOk 3
      ⟨1071, 1079, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od3_84 :
    m9t07p_03bbba_odBoxOk 3
      ⟨1079, 1087, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od3_85 :
    m9t07p_03bbba_odBoxOk 3
      ⟨1087, 1095, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od3_86 :
    m9t07p_03bbba_odBoxOk 3
      ⟨1095, 1103, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od3_87 :
    m9t07p_03bbba_odBoxOk 3
      ⟨1103, 1111, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od3_88 :
    m9t07p_03bbba_odBoxOk 3
      ⟨1111, 1119, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od3_89 :
    m9t07p_03bbba_odBoxOk 3
      ⟨1119, 1127, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od3_90 :
    m9t07p_03bbba_odBoxOk 3
      ⟨1127, 1135, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od3_91 :
    m9t07p_03bbba_odBoxOk 3
      ⟨1135, 1143, 128, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od3_92 :
    m9t07p_03bbba_odBoxOk 3
      ⟨1143, 1151, 128, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od3_93 :
    m9t07p_03bbba_odBoxOk 3
      ⟨1151, 1159, 128, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od3_94 :
    m9t07p_03bbba_odBoxOk 3
      ⟨1159, 1163, 128, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od3_95 :
    m9t07p_03bbba_odBoxOk 3
      ⟨1163, 1167, 128, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od3_96 :
    m9t07p_03bbba_odBoxOk 3
      ⟨1167, 1171, 128, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od3_97 :
    m9t07p_03bbba_odBoxOk 3
      ⟨1171, 1175, 128, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od3_98 :
    m9t07p_03bbba_odBoxOk 3
      ⟨1175, 1179, 128, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od3_99 :
    m9t07p_03bbba_odBoxOk 3
      ⟨1179, 1183, 128, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od3_100 :
    m9t07p_03bbba_odBoxOk 3
      ⟨1183, 1187, 128, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od3_101 :
    m9t07p_03bbba_odBoxOk 3
      ⟨1187, 1191, 128, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od3_102 :
    m9t07p_03bbba_odBoxOk 3
      ⟨1191, 1195, 128, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od3_103 :
    m9t07p_03bbba_odBoxOk 3
      ⟨1195, 1199, 128, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od3_104 :
    m9t07p_03bbba_odBoxOk 3
      ⟨1199, 1203, 128, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od3_105 :
    m9t07p_03bbba_odBoxOk 3
      ⟨1203, 1207, 128, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od3_106 :
    m9t07p_03bbba_odBoxOk 3
      ⟨1207, 1211, 128, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od3_107 :
    m9t07p_03bbba_odBoxOk 3
      ⟨1211, 1215, 128, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od3_108 :
    m9t07p_03bbba_odBoxOk 3
      ⟨1215, 1219, 128, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od3_109 :
    m9t07p_03bbba_odBoxOk 3
      ⟨1219, 1223, 128, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od3_110 :
    m9t07p_03bbba_odBoxOk 3
      ⟨1223, 1227, 128, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od3_111 :
    m9t07p_03bbba_odBoxOk 3
      ⟨1227, 1231, 128, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od3_112 :
    m9t07p_03bbba_odBoxOk 3
      ⟨1231, 1239, 128, 39, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od3_113 :
    m9t07p_03bbba_odBoxOk 3
      ⟨1239, 1247, 128, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od3_114 :
    m9t07p_03bbba_odBoxOk 3
      ⟨1247, 1255, 128, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od3_115 :
    m9t07p_03bbba_odBoxOk 3
      ⟨1255, 1263, 128, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od3_116 :
    m9t07p_03bbba_odBoxOk 3
      ⟨1263, 1271, 128, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od3_117 :
    m9t07p_03bbba_odBoxOk 3
      ⟨1271, 1279, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od3_118 :
    m9t07p_03bbba_odBoxOk 3
      ⟨1279, 1287, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od3_119 :
    m9t07p_03bbba_odBoxOk 3
      ⟨1287, 1295, 128, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od3_120 :
    m9t07p_03bbba_odBoxOk 3
      ⟨1295, 1303, 128, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od3_121 :
    m9t07p_03bbba_odBoxOk 3
      ⟨1303, 1319, 128, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od3_122 :
    m9t07p_03bbba_odBoxOk 3
      ⟨1319, 1335, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od3_123 :
    m9t07p_03bbba_odBoxOk 3
      ⟨1335, 1351, 128, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od3_124 :
    m9t07p_03bbba_odBoxOk 3
      ⟨1351, 1367, 128, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od3_125 :
    m9t07p_03bbba_odBoxOk 3
      ⟨1367, 1383, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od3_126 :
    m9t07p_03bbba_odBoxOk 3
      ⟨1383, 1399, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od3_127 :
    m9t07p_03bbba_odBoxOk 3
      ⟨1399, 1415, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od3_128 :
    m9t07p_03bbba_odBoxOk 3
      ⟨1415, 1431, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od3_129 :
    m9t07p_03bbba_odBoxOk 3
      ⟨1431, 1447, 128, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od3_130 :
    m9t07p_03bbba_odBoxOk 3
      ⟨1447, 1463, 128, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od3_131 :
    m9t07p_03bbba_odBoxOk 3
      ⟨1463, 1479, 128, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od3_132 :
    m9t07p_03bbba_odBoxOk 3
      ⟨1479, 1511, 128, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od3_133 :
    m9t07p_03bbba_odBoxOk 3
      ⟨1511, 1543, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od3_134 :
    m9t07p_03bbba_odBoxOk 3
      ⟨1543, 1575, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od3_135 :
    m9t07p_03bbba_odBoxOk 3
      ⟨1575, 1607, 128, 36, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od3_136 :
    m9t07p_03bbba_odBoxOk 3
      ⟨1607, 1639, 128, 36, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od3_137 :
    m9t07p_03bbba_odBoxOk 3
      ⟨1639, 1671, 128, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od3_138 :
    m9t07p_03bbba_odBoxOk 3
      ⟨1671, 1703, 128, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od3_139 :
    m9t07p_03bbba_odBoxOk 3
      ⟨1703, 1735, 128, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od3_140 :
    m9t07p_03bbba_odBoxOk 3
      ⟨1735, 1767, 128, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od3_141 :
    m9t07p_03bbba_odBoxOk 3
      ⟨1767, 1799, 128, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od3_142 :
    m9t07p_03bbba_odBoxOk 3
      ⟨1799, 1831, 128, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od3_143 :
    m9t07p_03bbba_odBoxOk 3
      ⟨1831, 1863, 128, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od3_144 :
    m9t07p_03bbba_odBoxOk 3
      ⟨1863, 1927, 128, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od3_145 :
    m9t07p_03bbba_odBoxOk 3
      ⟨1927, 1991, 128, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od3_146 :
    m9t07p_03bbba_odBoxOk 3
      ⟨1991, 2055, 128, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od3_147 :
    m9t07p_03bbba_odBoxOk 3
      ⟨2055, 2119, 128, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od3_148 :
    m9t07p_03bbba_odBoxOk 3
      ⟨2119, 2183, 128, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od3_149 :
    m9t07p_03bbba_odBoxOk 3
      ⟨2183, 2247, 128, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od3_150 :
    m9t07p_03bbba_odBoxOk 3
      ⟨2247, 2311, 128, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od3_151 :
    m9t07p_03bbba_odBoxOk 3
      ⟨2311, 2375, 128, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od3_152 :
    m9t07p_03bbba_odBoxOk 3
      ⟨2375, 2439, 128, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od3_153 :
    m9t07p_03bbba_odBoxOk 3
      ⟨2439, 2503, 128, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od3_154 :
    m9t07p_03bbba_odBoxOk 3
      ⟨2503, 2567, 128, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od3_155 :
    m9t07p_03bbba_odBoxOk 3
      ⟨2567, 2631, 128, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od3_156 :
    m9t07p_03bbba_odBoxOk 3
      ⟨2631, 2759, 128, 28, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od3_157 :
    m9t07p_03bbba_odBoxOk 3
      ⟨2759, 2887, 128, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od3_158 :
    m9t07p_03bbba_odBoxOk 3
      ⟨2887, 3015, 128, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od3_159 :
    m9t07p_03bbba_odBoxOk 3
      ⟨3015, 3143, 128, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od3_160 :
    m9t07p_03bbba_odBoxOk 3
      ⟨3143, 3271, 128, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od3_161 :
    m9t07p_03bbba_odBoxOk 3
      ⟨3271, 3399, 128, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od3_162 :
    m9t07p_03bbba_odBoxOk 3
      ⟨3399, 3527, 128, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od3_163 :
    m9t07p_03bbba_odBoxOk 3
      ⟨3527, 3655, 128, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od3_164 :
    m9t07p_03bbba_odBoxOk 3
      ⟨3655, 3783, 128, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od3_165 :
    m9t07p_03bbba_odBoxOk 3
      ⟨3783, 3911, 128, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od3_166 :
    m9t07p_03bbba_odBoxOk 3
      ⟨3911, 4039, 128, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od3_167 :
    m9t07p_03bbba_odBoxOk 3
      ⟨4039, 4167, 128, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od3_168 :
    m9t07p_03bbba_odBoxOk 3
      ⟨4167, 4295, 128, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od3_169 :
    m9t07p_03bbba_odBoxOk 3
      ⟨4295, 4423, 128, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od3_170 :
    m9t07p_03bbba_odBoxOk 3
      ⟨4423, 4679, 128, 14, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od3_171 :
    m9t07p_03bbba_odBoxOk 3
      ⟨4679, 4935, 128, 12, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od3_172 :
    m9t07p_03bbba_odBoxOk 3
      ⟨4935, 5191, 128, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od3_173 :
    m9t07p_03bbba_odBoxOk 3
      ⟨5191, 5447, 128, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od3_174 :
    m9t07p_03bbba_odBoxOk 3
      ⟨5447, 5703, 128, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od3_175 :
    m9t07p_03bbba_odBoxOk 3
      ⟨11406, 11847, 256, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od3_176 :
    m9t07p_03bbba_odBoxOk 3
      ⟨11847, 12288, 256, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbba_od3_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07p_03bbba_pPos m9t07p_03bbba_pNeg m9t07p_03bbba_pPosCol m9t07p_03bbba_pNegCol
      4134 4135 11178 11180 8000 3
      48 1
      727 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07p_03bbba_pPos m9t07p_03bbba_pNeg m9t07p_03bbba_pPosCol m9t07p_03bbba_pNegCol
      4134 4135 11178 11180 8000 3
      48 1
      4 1 (m9t07p_03bbba_od3_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od3_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od3_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od3_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od3_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od3_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od3_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od3_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od3_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od3_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od3_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od3_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od3_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od3_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od3_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od3_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od3_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od3_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od3_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od3_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od3_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od3_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od3_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od3_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od3_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od3_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od3_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od3_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od3_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od3_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od3_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od3_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od3_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od3_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od3_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od3_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od3_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od3_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od3_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od3_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od3_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od3_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od3_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od3_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od3_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od3_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od3_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od3_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od3_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od3_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od3_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od3_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od3_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od3_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od3_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od3_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od3_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od3_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od3_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od3_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od3_59 <|
  hr
private theorem m9t07p_03bbba_od3_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07p_03bbba_pPos m9t07p_03bbba_pNeg m9t07p_03bbba_pPosCol m9t07p_03bbba_pNegCol
      4134 4135 11178 11180 8000 3
      48 1
      1295 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07p_03bbba_pPos m9t07p_03bbba_pNeg m9t07p_03bbba_pPosCol m9t07p_03bbba_pNegCol
      4134 4135 11178 11180 8000 3
      48 1
      727 128 (m9t07p_03bbba_od3_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od3_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od3_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od3_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od3_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od3_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od3_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od3_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od3_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od3_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od3_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od3_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od3_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od3_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od3_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od3_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od3_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od3_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od3_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od3_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od3_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od3_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od3_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od3_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od3_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od3_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od3_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od3_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od3_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od3_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od3_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od3_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od3_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od3_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od3_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od3_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od3_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od3_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od3_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od3_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od3_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od3_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od3_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od3_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od3_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od3_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od3_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od3_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od3_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od3_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od3_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od3_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od3_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od3_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od3_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od3_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od3_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od3_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od3_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od3_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od3_119 <|
  hr
private theorem m9t07p_03bbba_od3_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07p_03bbba_pPos m9t07p_03bbba_pNeg m9t07p_03bbba_pPosCol m9t07p_03bbba_pNegCol
      4134 4135 11178 11180 8000 3
      48 1
      1295 128 m9t07p_03bbba_od3_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od3_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od3_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od3_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od3_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od3_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od3_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od3_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od3_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od3_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od3_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od3_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od3_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od3_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od3_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od3_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od3_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od3_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od3_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od3_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od3_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od3_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od3_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od3_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od3_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od3_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od3_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od3_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od3_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od3_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od3_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od3_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od3_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od3_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od3_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od3_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od3_155 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od3_156 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od3_157 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od3_158 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od3_159 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od3_160 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od3_161 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od3_162 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od3_163 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od3_164 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od3_165 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od3_166 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od3_167 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od3_168 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od3_169 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od3_170 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od3_171 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od3_172 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od3_173 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od3_174 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od3_175 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbba_od3_176 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m9t07p_03bbba_od3_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07p_03bbba_pPos m9t07p_03bbba_pNeg m9t07p_03bbba_pPosCol m9t07p_03bbba_pNegCol
      4134 4135 11178 11180 8000 3
      48 1
      4 1 m9t07p_03bbba_od3_boxes = true :=
  m9t07p_03bbba_od3_ok_s0 <|
  m9t07p_03bbba_od3_ok_s1 <|
  m9t07p_03bbba_od3_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
