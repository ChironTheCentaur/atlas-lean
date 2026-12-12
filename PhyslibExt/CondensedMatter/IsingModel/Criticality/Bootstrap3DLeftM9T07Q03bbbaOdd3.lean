/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T07Q03bbbaCore

/-!
# Mixed Odd Chunk 3 for `[0.51675,0.516875]x[1.39825,1.3985]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [3..3]` for `m9t07q_03bbba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9t07q_03bbba_od3_0 :
    m9t07q_03bbba_odBoxOk 3
      ⟨128, 129, 32, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbba_od3_1 :
    m9t07q_03bbba_odBoxOk 3
      ⟨129, 130, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbba_od3_2 :
    m9t07q_03bbba_odBoxOk 3
      ⟨130, 131, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbba_od3_3 :
    m9t07q_03bbba_odBoxOk 3
      ⟨131, 133, 32, 44, 14, 4, true⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbba_od3_4 :
    m9t07q_03bbba_odBoxOk 3
      ⟨133, 135, 32, 44, 13, 4, true⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbba_od3_5 :
    m9t07q_03bbba_odBoxOk 3
      ⟨135, 137, 32, 44, 14, 4, true⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbba_od3_6 :
    m9t07q_03bbba_odBoxOk 3
      ⟨137, 138, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbba_od3_7 :
    m9t07q_03bbba_odBoxOk 3
      ⟨138, 139, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbba_od3_8 :
    m9t07q_03bbba_odBoxOk 3
      ⟨139, 140, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbba_od3_9 :
    m9t07q_03bbba_odBoxOk 3
      ⟨140, 141, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbba_od3_10 :
    m9t07q_03bbba_odBoxOk 3
      ⟨141, 142, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbba_od3_11 :
    m9t07q_03bbba_odBoxOk 3
      ⟨142, 143, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbba_od3_12 :
    m9t07q_03bbba_odBoxOk 3
      ⟨143, 144, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbba_od3_13 :
    m9t07q_03bbba_odBoxOk 3
      ⟨288, 289, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbba_od3_14 :
    m9t07q_03bbba_odBoxOk 3
      ⟨289, 290, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbba_od3_15 :
    m9t07q_03bbba_odBoxOk 3
      ⟨290, 291, 64, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbba_od3_16 :
    m9t07q_03bbba_odBoxOk 3
      ⟨582, 583, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbba_od3_17 :
    m9t07q_03bbba_odBoxOk 3
      ⟨583, 584, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbba_od3_18 :
    m9t07q_03bbba_odBoxOk 3
      ⟨584, 585, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbba_od3_19 :
    m9t07q_03bbba_odBoxOk 3
      ⟨585, 586, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbba_od3_20 :
    m9t07q_03bbba_odBoxOk 3
      ⟨586, 587, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbba_od3_21 :
    m9t07q_03bbba_odBoxOk 3
      ⟨587, 588, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbba_od3_22 :
    m9t07q_03bbba_odBoxOk 3
      ⟨588, 589, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbba_od3_23 :
    m9t07q_03bbba_odBoxOk 3
      ⟨589, 590, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbba_od3_24 :
    m9t07q_03bbba_odBoxOk 3
      ⟨590, 591, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbba_od3_25 :
    m9t07q_03bbba_odBoxOk 3
      ⟨591, 592, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbba_od3_26 :
    m9t07q_03bbba_odBoxOk 3
      ⟨592, 593, 128, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbba_od3_27 :
    m9t07q_03bbba_odBoxOk 3
      ⟨593, 594, 128, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbba_od3_28 :
    m9t07q_03bbba_odBoxOk 3
      ⟨594, 595, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbba_od3_29 :
    m9t07q_03bbba_odBoxOk 3
      ⟨595, 596, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbba_od3_30 :
    m9t07q_03bbba_odBoxOk 3
      ⟨596, 597, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbba_od3_31 :
    m9t07q_03bbba_odBoxOk 3
      ⟨597, 598, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbba_od3_32 :
    m9t07q_03bbba_odBoxOk 3
      ⟨598, 599, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbba_od3_33 :
    m9t07q_03bbba_odBoxOk 3
      ⟨599, 600, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbba_od3_34 :
    m9t07q_03bbba_odBoxOk 3
      ⟨600, 601, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbba_od3_35 :
    m9t07q_03bbba_odBoxOk 3
      ⟨601, 603, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbba_od3_36 :
    m9t07q_03bbba_odBoxOk 3
      ⟨603, 605, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbba_od3_37 :
    m9t07q_03bbba_odBoxOk 3
      ⟨605, 607, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbba_od3_38 :
    m9t07q_03bbba_odBoxOk 3
      ⟨607, 609, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbba_od3_39 :
    m9t07q_03bbba_odBoxOk 3
      ⟨609, 611, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbba_od3_40 :
    m9t07q_03bbba_odBoxOk 3
      ⟨611, 613, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbba_od3_41 :
    m9t07q_03bbba_odBoxOk 3
      ⟨613, 615, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbba_od3_42 :
    m9t07q_03bbba_odBoxOk 3
      ⟨615, 619, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbba_od3_43 :
    m9t07q_03bbba_odBoxOk 3
      ⟨619, 623, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbba_od3_44 :
    m9t07q_03bbba_odBoxOk 3
      ⟨623, 627, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbba_od3_45 :
    m9t07q_03bbba_odBoxOk 3
      ⟨627, 631, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbba_od3_46 :
    m9t07q_03bbba_odBoxOk 3
      ⟨631, 635, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbba_od3_47 :
    m9t07q_03bbba_odBoxOk 3
      ⟨635, 639, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbba_od3_48 :
    m9t07q_03bbba_odBoxOk 3
      ⟨639, 643, 128, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbba_od3_49 :
    m9t07q_03bbba_odBoxOk 3
      ⟨643, 651, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbba_od3_50 :
    m9t07q_03bbba_odBoxOk 3
      ⟨651, 659, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbba_od3_51 :
    m9t07q_03bbba_odBoxOk 3
      ⟨659, 667, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbba_od3_52 :
    m9t07q_03bbba_odBoxOk 3
      ⟨667, 675, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbba_od3_53 :
    m9t07q_03bbba_odBoxOk 3
      ⟨675, 683, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbba_od3_54 :
    m9t07q_03bbba_odBoxOk 3
      ⟨683, 691, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbba_od3_55 :
    m9t07q_03bbba_odBoxOk 3
      ⟨691, 699, 128, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbba_od3_56 :
    m9t07q_03bbba_odBoxOk 3
      ⟨699, 707, 128, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbba_od3_57 :
    m9t07q_03bbba_odBoxOk 3
      ⟨707, 715, 128, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbba_od3_58 :
    m9t07q_03bbba_odBoxOk 3
      ⟨715, 723, 128, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbba_od3_59 :
    m9t07q_03bbba_odBoxOk 3
      ⟨723, 739, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbba_od3_60 :
    m9t07q_03bbba_odBoxOk 3
      ⟨739, 755, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbba_od3_61 :
    m9t07q_03bbba_odBoxOk 3
      ⟨755, 771, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbba_od3_62 :
    m9t07q_03bbba_odBoxOk 3
      ⟨771, 787, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbba_od3_63 :
    m9t07q_03bbba_odBoxOk 3
      ⟨787, 803, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbba_od3_64 :
    m9t07q_03bbba_odBoxOk 3
      ⟨803, 819, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbba_od3_65 :
    m9t07q_03bbba_odBoxOk 3
      ⟨819, 835, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbba_od3_66 :
    m9t07q_03bbba_odBoxOk 3
      ⟨835, 851, 128, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbba_od3_67 :
    m9t07q_03bbba_odBoxOk 3
      ⟨851, 867, 128, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbba_od3_68 :
    m9t07q_03bbba_odBoxOk 3
      ⟨867, 883, 128, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbba_od3_69 :
    m9t07q_03bbba_odBoxOk 3
      ⟨883, 899, 128, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbba_od3_70 :
    m9t07q_03bbba_odBoxOk 3
      ⟨899, 915, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbba_od3_71 :
    m9t07q_03bbba_odBoxOk 3
      ⟨915, 931, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbba_od3_72 :
    m9t07q_03bbba_odBoxOk 3
      ⟨931, 947, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbba_od3_73 :
    m9t07q_03bbba_odBoxOk 3
      ⟨947, 963, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbba_od3_74 :
    m9t07q_03bbba_odBoxOk 3
      ⟨963, 979, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbba_od3_75 :
    m9t07q_03bbba_odBoxOk 3
      ⟨979, 995, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbba_od3_76 :
    m9t07q_03bbba_odBoxOk 3
      ⟨995, 1011, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbba_od3_77 :
    m9t07q_03bbba_odBoxOk 3
      ⟨1011, 1027, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbba_od3_78 :
    m9t07q_03bbba_odBoxOk 3
      ⟨1027, 1043, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbba_od3_79 :
    m9t07q_03bbba_odBoxOk 3
      ⟨1043, 1059, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbba_od3_80 :
    m9t07q_03bbba_odBoxOk 3
      ⟨1059, 1075, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbba_od3_81 :
    m9t07q_03bbba_odBoxOk 3
      ⟨1075, 1091, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbba_od3_82 :
    m9t07q_03bbba_odBoxOk 3
      ⟨1091, 1107, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbba_od3_83 :
    m9t07q_03bbba_odBoxOk 3
      ⟨1107, 1123, 128, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbba_od3_84 :
    m9t07q_03bbba_odBoxOk 3
      ⟨1123, 1131, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbba_od3_85 :
    m9t07q_03bbba_odBoxOk 3
      ⟨1131, 1139, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbba_od3_86 :
    m9t07q_03bbba_odBoxOk 3
      ⟨1139, 1147, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbba_od3_87 :
    m9t07q_03bbba_odBoxOk 3
      ⟨1147, 1155, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbba_od3_88 :
    m9t07q_03bbba_odBoxOk 3
      ⟨1155, 1163, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbba_od3_89 :
    m9t07q_03bbba_odBoxOk 3
      ⟨1163, 1171, 128, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbba_od3_90 :
    m9t07q_03bbba_odBoxOk 3
      ⟨1171, 1179, 128, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbba_od3_91 :
    m9t07q_03bbba_odBoxOk 3
      ⟨1179, 1187, 128, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbba_od3_92 :
    m9t07q_03bbba_odBoxOk 3
      ⟨1187, 1195, 128, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbba_od3_93 :
    m9t07q_03bbba_odBoxOk 3
      ⟨1195, 1203, 128, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbba_od3_94 :
    m9t07q_03bbba_odBoxOk 3
      ⟨1203, 1211, 128, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbba_od3_95 :
    m9t07q_03bbba_odBoxOk 3
      ⟨1211, 1215, 128, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbba_od3_96 :
    m9t07q_03bbba_odBoxOk 3
      ⟨1215, 1219, 128, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbba_od3_97 :
    m9t07q_03bbba_odBoxOk 3
      ⟨1219, 1223, 128, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbba_od3_98 :
    m9t07q_03bbba_odBoxOk 3
      ⟨1223, 1227, 128, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbba_od3_99 :
    m9t07q_03bbba_odBoxOk 3
      ⟨1227, 1231, 128, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbba_od3_100 :
    m9t07q_03bbba_odBoxOk 3
      ⟨1231, 1235, 128, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbba_od3_101 :
    m9t07q_03bbba_odBoxOk 3
      ⟨1235, 1239, 128, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbba_od3_102 :
    m9t07q_03bbba_odBoxOk 3
      ⟨1239, 1243, 128, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbba_od3_103 :
    m9t07q_03bbba_odBoxOk 3
      ⟨1243, 1247, 128, 39, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbba_od3_104 :
    m9t07q_03bbba_odBoxOk 3
      ⟨1247, 1251, 128, 39, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbba_od3_105 :
    m9t07q_03bbba_odBoxOk 3
      ⟨1251, 1255, 128, 39, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbba_od3_106 :
    m9t07q_03bbba_odBoxOk 3
      ⟨1255, 1259, 128, 39, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbba_od3_107 :
    m9t07q_03bbba_odBoxOk 3
      ⟨1259, 1263, 128, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbba_od3_108 :
    m9t07q_03bbba_odBoxOk 3
      ⟨1263, 1267, 128, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbba_od3_109 :
    m9t07q_03bbba_odBoxOk 3
      ⟨1267, 1271, 128, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbba_od3_110 :
    m9t07q_03bbba_odBoxOk 3
      ⟨1271, 1275, 128, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbba_od3_111 :
    m9t07q_03bbba_odBoxOk 3
      ⟨1275, 1279, 128, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbba_od3_112 :
    m9t07q_03bbba_odBoxOk 3
      ⟨1279, 1283, 128, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbba_od3_113 :
    m9t07q_03bbba_odBoxOk 3
      ⟨1283, 1287, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbba_od3_114 :
    m9t07q_03bbba_odBoxOk 3
      ⟨1287, 1295, 128, 38, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbba_od3_115 :
    m9t07q_03bbba_odBoxOk 3
      ⟨1295, 1303, 128, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbba_od3_116 :
    m9t07q_03bbba_odBoxOk 3
      ⟨1303, 1311, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbba_od3_117 :
    m9t07q_03bbba_odBoxOk 3
      ⟨1311, 1319, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbba_od3_118 :
    m9t07q_03bbba_odBoxOk 3
      ⟨1319, 1327, 128, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbba_od3_119 :
    m9t07q_03bbba_odBoxOk 3
      ⟨1327, 1335, 128, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbba_od3_120 :
    m9t07q_03bbba_odBoxOk 3
      ⟨1335, 1343, 128, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbba_od3_121 :
    m9t07q_03bbba_odBoxOk 3
      ⟨1343, 1351, 128, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbba_od3_122 :
    m9t07q_03bbba_odBoxOk 3
      ⟨1351, 1359, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbba_od3_123 :
    m9t07q_03bbba_odBoxOk 3
      ⟨1359, 1375, 128, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbba_od3_124 :
    m9t07q_03bbba_odBoxOk 3
      ⟨1375, 1391, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbba_od3_125 :
    m9t07q_03bbba_odBoxOk 3
      ⟨1391, 1407, 128, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbba_od3_126 :
    m9t07q_03bbba_odBoxOk 3
      ⟨1407, 1423, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbba_od3_127 :
    m9t07q_03bbba_odBoxOk 3
      ⟨1423, 1439, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbba_od3_128 :
    m9t07q_03bbba_odBoxOk 3
      ⟨1439, 1455, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbba_od3_129 :
    m9t07q_03bbba_odBoxOk 3
      ⟨1455, 1471, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbba_od3_130 :
    m9t07q_03bbba_odBoxOk 3
      ⟨1471, 1487, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbba_od3_131 :
    m9t07q_03bbba_odBoxOk 3
      ⟨1487, 1503, 128, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbba_od3_132 :
    m9t07q_03bbba_odBoxOk 3
      ⟨1503, 1519, 128, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbba_od3_133 :
    m9t07q_03bbba_odBoxOk 3
      ⟨1519, 1551, 128, 37, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbba_od3_134 :
    m9t07q_03bbba_odBoxOk 3
      ⟨1551, 1583, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbba_od3_135 :
    m9t07q_03bbba_odBoxOk 3
      ⟨1583, 1615, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbba_od3_136 :
    m9t07q_03bbba_odBoxOk 3
      ⟨1615, 1647, 128, 36, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbba_od3_137 :
    m9t07q_03bbba_odBoxOk 3
      ⟨1647, 1679, 128, 36, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbba_od3_138 :
    m9t07q_03bbba_odBoxOk 3
      ⟨1679, 1711, 128, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbba_od3_139 :
    m9t07q_03bbba_odBoxOk 3
      ⟨1711, 1743, 128, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbba_od3_140 :
    m9t07q_03bbba_odBoxOk 3
      ⟨1743, 1775, 128, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbba_od3_141 :
    m9t07q_03bbba_odBoxOk 3
      ⟨1775, 1807, 128, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbba_od3_142 :
    m9t07q_03bbba_odBoxOk 3
      ⟨1807, 1839, 128, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbba_od3_143 :
    m9t07q_03bbba_odBoxOk 3
      ⟨1839, 1871, 128, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbba_od3_144 :
    m9t07q_03bbba_odBoxOk 3
      ⟨1871, 1903, 128, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbba_od3_145 :
    m9t07q_03bbba_odBoxOk 3
      ⟨1903, 1967, 128, 34, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbba_od3_146 :
    m9t07q_03bbba_odBoxOk 3
      ⟨1967, 2031, 128, 33, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbba_od3_147 :
    m9t07q_03bbba_odBoxOk 3
      ⟨2031, 2095, 128, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbba_od3_148 :
    m9t07q_03bbba_odBoxOk 3
      ⟨2095, 2159, 128, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbba_od3_149 :
    m9t07q_03bbba_odBoxOk 3
      ⟨2159, 2223, 128, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbba_od3_150 :
    m9t07q_03bbba_odBoxOk 3
      ⟨2223, 2287, 128, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbba_od3_151 :
    m9t07q_03bbba_odBoxOk 3
      ⟨2287, 2351, 128, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbba_od3_152 :
    m9t07q_03bbba_odBoxOk 3
      ⟨2351, 2415, 128, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbba_od3_153 :
    m9t07q_03bbba_odBoxOk 3
      ⟨2415, 2479, 128, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbba_od3_154 :
    m9t07q_03bbba_odBoxOk 3
      ⟨2479, 2543, 128, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbba_od3_155 :
    m9t07q_03bbba_odBoxOk 3
      ⟨2543, 2607, 128, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbba_od3_156 :
    m9t07q_03bbba_odBoxOk 3
      ⟨2607, 2671, 128, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbba_od3_157 :
    m9t07q_03bbba_odBoxOk 3
      ⟨2671, 2735, 128, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbba_od3_158 :
    m9t07q_03bbba_odBoxOk 3
      ⟨2735, 2863, 128, 27, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbba_od3_159 :
    m9t07q_03bbba_odBoxOk 3
      ⟨2863, 2991, 128, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbba_od3_160 :
    m9t07q_03bbba_odBoxOk 3
      ⟨2991, 3119, 128, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbba_od3_161 :
    m9t07q_03bbba_odBoxOk 3
      ⟨3119, 3247, 128, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbba_od3_162 :
    m9t07q_03bbba_odBoxOk 3
      ⟨3247, 3375, 128, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbba_od3_163 :
    m9t07q_03bbba_odBoxOk 3
      ⟨3375, 3503, 128, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbba_od3_164 :
    m9t07q_03bbba_odBoxOk 3
      ⟨3503, 3631, 128, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbba_od3_165 :
    m9t07q_03bbba_odBoxOk 3
      ⟨3631, 3759, 128, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbba_od3_166 :
    m9t07q_03bbba_odBoxOk 3
      ⟨3759, 3887, 128, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbba_od3_167 :
    m9t07q_03bbba_odBoxOk 3
      ⟨3887, 4015, 128, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbba_od3_168 :
    m9t07q_03bbba_odBoxOk 3
      ⟨4015, 4143, 128, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbba_od3_169 :
    m9t07q_03bbba_odBoxOk 3
      ⟨4143, 4271, 128, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbba_od3_170 :
    m9t07q_03bbba_odBoxOk 3
      ⟨4271, 4399, 128, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbba_od3_171 :
    m9t07q_03bbba_odBoxOk 3
      ⟨4399, 4527, 128, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbba_od3_172 :
    m9t07q_03bbba_odBoxOk 3
      ⟨4527, 4655, 128, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbba_od3_173 :
    m9t07q_03bbba_odBoxOk 3
      ⟨4655, 4911, 128, 12, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbba_od3_174 :
    m9t07q_03bbba_odBoxOk 3
      ⟨4911, 5167, 128, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbba_od3_175 :
    m9t07q_03bbba_odBoxOk 3
      ⟨5167, 5423, 128, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbba_od3_176 :
    m9t07q_03bbba_odBoxOk 3
      ⟨5423, 5679, 128, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbba_od3_177 :
    m9t07q_03bbba_odBoxOk 3
      ⟨11358, 11823, 256, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbba_od3_178 :
    m9t07q_03bbba_odBoxOk 3
      ⟨11823, 12288, 256, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbba_od3_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07q_03bbba_pPos m9t07q_03bbba_pNeg m9t07q_03bbba_pPosCol m9t07q_03bbba_pNegCol
      4134 4135 11186 11188 8000 3
      48 1
      739 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07q_03bbba_pPos m9t07q_03bbba_pNeg m9t07q_03bbba_pPosCol m9t07q_03bbba_pNegCol
      4134 4135 11186 11188 8000 3
      48 1
      4 1 (m9t07q_03bbba_od3_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbba_od3_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbba_od3_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbba_od3_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbba_od3_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbba_od3_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbba_od3_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbba_od3_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbba_od3_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbba_od3_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbba_od3_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbba_od3_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbba_od3_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbba_od3_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbba_od3_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbba_od3_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbba_od3_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbba_od3_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbba_od3_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbba_od3_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbba_od3_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbba_od3_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbba_od3_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbba_od3_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbba_od3_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbba_od3_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbba_od3_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbba_od3_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbba_od3_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbba_od3_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbba_od3_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbba_od3_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbba_od3_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbba_od3_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbba_od3_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbba_od3_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbba_od3_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbba_od3_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbba_od3_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbba_od3_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbba_od3_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbba_od3_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbba_od3_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbba_od3_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbba_od3_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbba_od3_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbba_od3_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbba_od3_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbba_od3_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbba_od3_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbba_od3_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbba_od3_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbba_od3_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbba_od3_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbba_od3_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbba_od3_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbba_od3_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbba_od3_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbba_od3_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbba_od3_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbba_od3_59 <|
  hr
private theorem m9t07q_03bbba_od3_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07q_03bbba_pPos m9t07q_03bbba_pNeg m9t07q_03bbba_pPosCol m9t07q_03bbba_pNegCol
      4134 4135 11186 11188 8000 3
      48 1
      1335 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07q_03bbba_pPos m9t07q_03bbba_pNeg m9t07q_03bbba_pPosCol m9t07q_03bbba_pNegCol
      4134 4135 11186 11188 8000 3
      48 1
      739 128 (m9t07q_03bbba_od3_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbba_od3_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbba_od3_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbba_od3_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbba_od3_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbba_od3_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbba_od3_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbba_od3_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbba_od3_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbba_od3_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbba_od3_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbba_od3_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbba_od3_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbba_od3_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbba_od3_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbba_od3_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbba_od3_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbba_od3_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbba_od3_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbba_od3_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbba_od3_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbba_od3_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbba_od3_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbba_od3_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbba_od3_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbba_od3_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbba_od3_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbba_od3_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbba_od3_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbba_od3_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbba_od3_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbba_od3_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbba_od3_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbba_od3_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbba_od3_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbba_od3_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbba_od3_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbba_od3_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbba_od3_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbba_od3_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbba_od3_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbba_od3_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbba_od3_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbba_od3_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbba_od3_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbba_od3_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbba_od3_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbba_od3_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbba_od3_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbba_od3_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbba_od3_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbba_od3_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbba_od3_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbba_od3_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbba_od3_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbba_od3_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbba_od3_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbba_od3_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbba_od3_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbba_od3_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbba_od3_119 <|
  hr
private theorem m9t07q_03bbba_od3_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07q_03bbba_pPos m9t07q_03bbba_pNeg m9t07q_03bbba_pPosCol m9t07q_03bbba_pNegCol
      4134 4135 11186 11188 8000 3
      48 1
      1335 128 m9t07q_03bbba_od3_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbba_od3_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbba_od3_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbba_od3_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbba_od3_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbba_od3_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbba_od3_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbba_od3_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbba_od3_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbba_od3_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbba_od3_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbba_od3_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbba_od3_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbba_od3_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbba_od3_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbba_od3_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbba_od3_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbba_od3_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbba_od3_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbba_od3_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbba_od3_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbba_od3_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbba_od3_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbba_od3_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbba_od3_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbba_od3_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbba_od3_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbba_od3_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbba_od3_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbba_od3_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbba_od3_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbba_od3_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbba_od3_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbba_od3_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbba_od3_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbba_od3_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbba_od3_155 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbba_od3_156 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbba_od3_157 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbba_od3_158 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbba_od3_159 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbba_od3_160 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbba_od3_161 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbba_od3_162 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbba_od3_163 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbba_od3_164 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbba_od3_165 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbba_od3_166 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbba_od3_167 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbba_od3_168 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbba_od3_169 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbba_od3_170 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbba_od3_171 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbba_od3_172 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbba_od3_173 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbba_od3_174 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbba_od3_175 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbba_od3_176 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbba_od3_177 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbba_od3_178 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m9t07q_03bbba_od3_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07q_03bbba_pPos m9t07q_03bbba_pNeg m9t07q_03bbba_pPosCol m9t07q_03bbba_pNegCol
      4134 4135 11186 11188 8000 3
      48 1
      4 1 m9t07q_03bbba_od3_boxes = true :=
  m9t07q_03bbba_od3_ok_s0 <|
  m9t07q_03bbba_od3_ok_s1 <|
  m9t07q_03bbba_od3_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
