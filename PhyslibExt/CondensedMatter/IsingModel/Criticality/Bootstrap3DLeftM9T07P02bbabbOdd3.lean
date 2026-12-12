/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T07P02bbabbCore

/-!
# Mixed Odd Chunk 3 for `[0.516875,0.517]x[1.396625,1.39675]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [3..3]` for `m9t07p_02bbabb` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9t07p_02bbabb_od3_0 :
    m9t07p_02bbabb_odBoxOk 3
      ⟨128, 129, 32, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od3_1 :
    m9t07p_02bbabb_odBoxOk 3
      ⟨129, 130, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od3_2 :
    m9t07p_02bbabb_odBoxOk 3
      ⟨130, 131, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od3_3 :
    m9t07p_02bbabb_odBoxOk 3
      ⟨131, 133, 32, 44, 13, 4, true⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od3_4 :
    m9t07p_02bbabb_odBoxOk 3
      ⟨133, 135, 32, 44, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od3_5 :
    m9t07p_02bbabb_odBoxOk 3
      ⟨135, 137, 32, 44, 13, 4, true⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od3_6 :
    m9t07p_02bbabb_odBoxOk 3
      ⟨137, 138, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od3_7 :
    m9t07p_02bbabb_odBoxOk 3
      ⟨138, 139, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od3_8 :
    m9t07p_02bbabb_odBoxOk 3
      ⟨139, 140, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od3_9 :
    m9t07p_02bbabb_odBoxOk 3
      ⟨140, 141, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od3_10 :
    m9t07p_02bbabb_odBoxOk 3
      ⟨141, 142, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od3_11 :
    m9t07p_02bbabb_odBoxOk 3
      ⟨142, 143, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od3_12 :
    m9t07p_02bbabb_odBoxOk 3
      ⟨143, 144, 32, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od3_13 :
    m9t07p_02bbabb_odBoxOk 3
      ⟨288, 289, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od3_14 :
    m9t07p_02bbabb_odBoxOk 3
      ⟨289, 290, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od3_15 :
    m9t07p_02bbabb_odBoxOk 3
      ⟨580, 581, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od3_16 :
    m9t07p_02bbabb_odBoxOk 3
      ⟨581, 582, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od3_17 :
    m9t07p_02bbabb_odBoxOk 3
      ⟨582, 583, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od3_18 :
    m9t07p_02bbabb_odBoxOk 3
      ⟨583, 584, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od3_19 :
    m9t07p_02bbabb_odBoxOk 3
      ⟨584, 585, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od3_20 :
    m9t07p_02bbabb_odBoxOk 3
      ⟨585, 586, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od3_21 :
    m9t07p_02bbabb_odBoxOk 3
      ⟨586, 587, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od3_22 :
    m9t07p_02bbabb_odBoxOk 3
      ⟨587, 588, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od3_23 :
    m9t07p_02bbabb_odBoxOk 3
      ⟨588, 589, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od3_24 :
    m9t07p_02bbabb_odBoxOk 3
      ⟨589, 590, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od3_25 :
    m9t07p_02bbabb_odBoxOk 3
      ⟨590, 591, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od3_26 :
    m9t07p_02bbabb_odBoxOk 3
      ⟨591, 592, 128, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od3_27 :
    m9t07p_02bbabb_odBoxOk 3
      ⟨592, 593, 128, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od3_28 :
    m9t07p_02bbabb_odBoxOk 3
      ⟨593, 594, 128, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od3_29 :
    m9t07p_02bbabb_odBoxOk 3
      ⟨594, 595, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od3_30 :
    m9t07p_02bbabb_odBoxOk 3
      ⟨595, 596, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od3_31 :
    m9t07p_02bbabb_odBoxOk 3
      ⟨596, 597, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od3_32 :
    m9t07p_02bbabb_odBoxOk 3
      ⟨597, 598, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od3_33 :
    m9t07p_02bbabb_odBoxOk 3
      ⟨598, 599, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od3_34 :
    m9t07p_02bbabb_odBoxOk 3
      ⟨599, 600, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od3_35 :
    m9t07p_02bbabb_odBoxOk 3
      ⟨600, 601, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od3_36 :
    m9t07p_02bbabb_odBoxOk 3
      ⟨601, 603, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od3_37 :
    m9t07p_02bbabb_odBoxOk 3
      ⟨603, 605, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od3_38 :
    m9t07p_02bbabb_odBoxOk 3
      ⟨605, 607, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od3_39 :
    m9t07p_02bbabb_odBoxOk 3
      ⟨607, 609, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od3_40 :
    m9t07p_02bbabb_odBoxOk 3
      ⟨609, 611, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od3_41 :
    m9t07p_02bbabb_odBoxOk 3
      ⟨611, 613, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od3_42 :
    m9t07p_02bbabb_odBoxOk 3
      ⟨613, 615, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od3_43 :
    m9t07p_02bbabb_odBoxOk 3
      ⟨615, 619, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od3_44 :
    m9t07p_02bbabb_odBoxOk 3
      ⟨619, 623, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od3_45 :
    m9t07p_02bbabb_odBoxOk 3
      ⟨623, 627, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od3_46 :
    m9t07p_02bbabb_odBoxOk 3
      ⟨627, 631, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od3_47 :
    m9t07p_02bbabb_odBoxOk 3
      ⟨631, 635, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od3_48 :
    m9t07p_02bbabb_odBoxOk 3
      ⟨635, 639, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od3_49 :
    m9t07p_02bbabb_odBoxOk 3
      ⟨639, 643, 128, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od3_50 :
    m9t07p_02bbabb_odBoxOk 3
      ⟨643, 651, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od3_51 :
    m9t07p_02bbabb_odBoxOk 3
      ⟨651, 659, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od3_52 :
    m9t07p_02bbabb_odBoxOk 3
      ⟨659, 667, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od3_53 :
    m9t07p_02bbabb_odBoxOk 3
      ⟨667, 675, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od3_54 :
    m9t07p_02bbabb_odBoxOk 3
      ⟨675, 683, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od3_55 :
    m9t07p_02bbabb_odBoxOk 3
      ⟨683, 691, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od3_56 :
    m9t07p_02bbabb_odBoxOk 3
      ⟨691, 699, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od3_57 :
    m9t07p_02bbabb_odBoxOk 3
      ⟨699, 707, 128, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od3_58 :
    m9t07p_02bbabb_odBoxOk 3
      ⟨707, 715, 128, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od3_59 :
    m9t07p_02bbabb_odBoxOk 3
      ⟨715, 723, 128, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od3_60 :
    m9t07p_02bbabb_odBoxOk 3
      ⟨723, 731, 128, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od3_61 :
    m9t07p_02bbabb_odBoxOk 3
      ⟨731, 747, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od3_62 :
    m9t07p_02bbabb_odBoxOk 3
      ⟨747, 763, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od3_63 :
    m9t07p_02bbabb_odBoxOk 3
      ⟨763, 779, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od3_64 :
    m9t07p_02bbabb_odBoxOk 3
      ⟨779, 795, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od3_65 :
    m9t07p_02bbabb_odBoxOk 3
      ⟨795, 811, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od3_66 :
    m9t07p_02bbabb_odBoxOk 3
      ⟨811, 827, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od3_67 :
    m9t07p_02bbabb_odBoxOk 3
      ⟨827, 843, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od3_68 :
    m9t07p_02bbabb_odBoxOk 3
      ⟨843, 859, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od3_69 :
    m9t07p_02bbabb_odBoxOk 3
      ⟨859, 875, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od3_70 :
    m9t07p_02bbabb_odBoxOk 3
      ⟨875, 891, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od3_71 :
    m9t07p_02bbabb_odBoxOk 3
      ⟨891, 907, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od3_72 :
    m9t07p_02bbabb_odBoxOk 3
      ⟨907, 923, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od3_73 :
    m9t07p_02bbabb_odBoxOk 3
      ⟨923, 939, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od3_74 :
    m9t07p_02bbabb_odBoxOk 3
      ⟨939, 955, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od3_75 :
    m9t07p_02bbabb_odBoxOk 3
      ⟨955, 971, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od3_76 :
    m9t07p_02bbabb_odBoxOk 3
      ⟨971, 987, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od3_77 :
    m9t07p_02bbabb_odBoxOk 3
      ⟨987, 1003, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od3_78 :
    m9t07p_02bbabb_odBoxOk 3
      ⟨1003, 1019, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od3_79 :
    m9t07p_02bbabb_odBoxOk 3
      ⟨1019, 1035, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od3_80 :
    m9t07p_02bbabb_odBoxOk 3
      ⟨1035, 1051, 128, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od3_81 :
    m9t07p_02bbabb_odBoxOk 3
      ⟨1051, 1059, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od3_82 :
    m9t07p_02bbabb_odBoxOk 3
      ⟨1059, 1067, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od3_83 :
    m9t07p_02bbabb_odBoxOk 3
      ⟨1067, 1075, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od3_84 :
    m9t07p_02bbabb_odBoxOk 3
      ⟨1075, 1083, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od3_85 :
    m9t07p_02bbabb_odBoxOk 3
      ⟨1083, 1091, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od3_86 :
    m9t07p_02bbabb_odBoxOk 3
      ⟨1091, 1099, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od3_87 :
    m9t07p_02bbabb_odBoxOk 3
      ⟨1099, 1107, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od3_88 :
    m9t07p_02bbabb_odBoxOk 3
      ⟨1107, 1115, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od3_89 :
    m9t07p_02bbabb_odBoxOk 3
      ⟨1115, 1123, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od3_90 :
    m9t07p_02bbabb_odBoxOk 3
      ⟨1123, 1131, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od3_91 :
    m9t07p_02bbabb_odBoxOk 3
      ⟨1131, 1139, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od3_92 :
    m9t07p_02bbabb_odBoxOk 3
      ⟨1139, 1147, 128, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od3_93 :
    m9t07p_02bbabb_odBoxOk 3
      ⟨1147, 1155, 128, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od3_94 :
    m9t07p_02bbabb_odBoxOk 3
      ⟨1155, 1163, 128, 39, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od3_95 :
    m9t07p_02bbabb_odBoxOk 3
      ⟨1163, 1167, 128, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od3_96 :
    m9t07p_02bbabb_odBoxOk 3
      ⟨1167, 1171, 128, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od3_97 :
    m9t07p_02bbabb_odBoxOk 3
      ⟨1171, 1175, 128, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od3_98 :
    m9t07p_02bbabb_odBoxOk 3
      ⟨1175, 1179, 128, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od3_99 :
    m9t07p_02bbabb_odBoxOk 3
      ⟨1179, 1183, 128, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od3_100 :
    m9t07p_02bbabb_odBoxOk 3
      ⟨1183, 1187, 128, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od3_101 :
    m9t07p_02bbabb_odBoxOk 3
      ⟨1187, 1191, 128, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od3_102 :
    m9t07p_02bbabb_odBoxOk 3
      ⟨1191, 1195, 128, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od3_103 :
    m9t07p_02bbabb_odBoxOk 3
      ⟨1195, 1199, 128, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od3_104 :
    m9t07p_02bbabb_odBoxOk 3
      ⟨1199, 1203, 128, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od3_105 :
    m9t07p_02bbabb_odBoxOk 3
      ⟨1203, 1207, 128, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od3_106 :
    m9t07p_02bbabb_odBoxOk 3
      ⟨1207, 1211, 128, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od3_107 :
    m9t07p_02bbabb_odBoxOk 3
      ⟨1211, 1215, 128, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od3_108 :
    m9t07p_02bbabb_odBoxOk 3
      ⟨1215, 1219, 128, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od3_109 :
    m9t07p_02bbabb_odBoxOk 3
      ⟨1219, 1223, 128, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od3_110 :
    m9t07p_02bbabb_odBoxOk 3
      ⟨1223, 1227, 128, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od3_111 :
    m9t07p_02bbabb_odBoxOk 3
      ⟨1227, 1235, 128, 39, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od3_112 :
    m9t07p_02bbabb_odBoxOk 3
      ⟨1235, 1243, 128, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od3_113 :
    m9t07p_02bbabb_odBoxOk 3
      ⟨1243, 1251, 128, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od3_114 :
    m9t07p_02bbabb_odBoxOk 3
      ⟨1251, 1259, 128, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od3_115 :
    m9t07p_02bbabb_odBoxOk 3
      ⟨1259, 1267, 128, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od3_116 :
    m9t07p_02bbabb_odBoxOk 3
      ⟨1267, 1275, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od3_117 :
    m9t07p_02bbabb_odBoxOk 3
      ⟨1275, 1283, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od3_118 :
    m9t07p_02bbabb_odBoxOk 3
      ⟨1283, 1291, 128, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od3_119 :
    m9t07p_02bbabb_odBoxOk 3
      ⟨1291, 1299, 128, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od3_120 :
    m9t07p_02bbabb_odBoxOk 3
      ⟨1299, 1307, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od3_121 :
    m9t07p_02bbabb_odBoxOk 3
      ⟨1307, 1323, 128, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od3_122 :
    m9t07p_02bbabb_odBoxOk 3
      ⟨1323, 1339, 128, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od3_123 :
    m9t07p_02bbabb_odBoxOk 3
      ⟨1339, 1355, 128, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od3_124 :
    m9t07p_02bbabb_odBoxOk 3
      ⟨1355, 1371, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od3_125 :
    m9t07p_02bbabb_odBoxOk 3
      ⟨1371, 1387, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od3_126 :
    m9t07p_02bbabb_odBoxOk 3
      ⟨1387, 1403, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od3_127 :
    m9t07p_02bbabb_odBoxOk 3
      ⟨1403, 1419, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od3_128 :
    m9t07p_02bbabb_odBoxOk 3
      ⟨1419, 1435, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od3_129 :
    m9t07p_02bbabb_odBoxOk 3
      ⟨1435, 1451, 128, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od3_130 :
    m9t07p_02bbabb_odBoxOk 3
      ⟨1451, 1467, 128, 37, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od3_131 :
    m9t07p_02bbabb_odBoxOk 3
      ⟨1467, 1499, 128, 37, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od3_132 :
    m9t07p_02bbabb_odBoxOk 3
      ⟨1499, 1531, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od3_133 :
    m9t07p_02bbabb_odBoxOk 3
      ⟨1531, 1563, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od3_134 :
    m9t07p_02bbabb_odBoxOk 3
      ⟨1563, 1595, 128, 36, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od3_135 :
    m9t07p_02bbabb_odBoxOk 3
      ⟨1595, 1627, 128, 36, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od3_136 :
    m9t07p_02bbabb_odBoxOk 3
      ⟨1627, 1659, 128, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od3_137 :
    m9t07p_02bbabb_odBoxOk 3
      ⟨1659, 1691, 128, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od3_138 :
    m9t07p_02bbabb_odBoxOk 3
      ⟨1691, 1723, 128, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od3_139 :
    m9t07p_02bbabb_odBoxOk 3
      ⟨1723, 1755, 128, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od3_140 :
    m9t07p_02bbabb_odBoxOk 3
      ⟨1755, 1787, 128, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od3_141 :
    m9t07p_02bbabb_odBoxOk 3
      ⟨1787, 1819, 128, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od3_142 :
    m9t07p_02bbabb_odBoxOk 3
      ⟨1819, 1851, 128, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od3_143 :
    m9t07p_02bbabb_odBoxOk 3
      ⟨1851, 1915, 128, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od3_144 :
    m9t07p_02bbabb_odBoxOk 3
      ⟨1915, 1979, 128, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od3_145 :
    m9t07p_02bbabb_odBoxOk 3
      ⟨1979, 2043, 128, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od3_146 :
    m9t07p_02bbabb_odBoxOk 3
      ⟨2043, 2107, 128, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od3_147 :
    m9t07p_02bbabb_odBoxOk 3
      ⟨2107, 2171, 128, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od3_148 :
    m9t07p_02bbabb_odBoxOk 3
      ⟨2171, 2235, 128, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od3_149 :
    m9t07p_02bbabb_odBoxOk 3
      ⟨2235, 2299, 128, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od3_150 :
    m9t07p_02bbabb_odBoxOk 3
      ⟨2299, 2363, 128, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od3_151 :
    m9t07p_02bbabb_odBoxOk 3
      ⟨2363, 2427, 128, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od3_152 :
    m9t07p_02bbabb_odBoxOk 3
      ⟨2427, 2491, 128, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od3_153 :
    m9t07p_02bbabb_odBoxOk 3
      ⟨2491, 2555, 128, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od3_154 :
    m9t07p_02bbabb_odBoxOk 3
      ⟨2555, 2619, 128, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od3_155 :
    m9t07p_02bbabb_odBoxOk 3
      ⟨2619, 2683, 128, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od3_156 :
    m9t07p_02bbabb_odBoxOk 3
      ⟨2683, 2811, 128, 28, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od3_157 :
    m9t07p_02bbabb_odBoxOk 3
      ⟨2811, 2939, 128, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od3_158 :
    m9t07p_02bbabb_odBoxOk 3
      ⟨2939, 3067, 128, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od3_159 :
    m9t07p_02bbabb_odBoxOk 3
      ⟨3067, 3195, 128, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od3_160 :
    m9t07p_02bbabb_odBoxOk 3
      ⟨3195, 3323, 128, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od3_161 :
    m9t07p_02bbabb_odBoxOk 3
      ⟨3323, 3451, 128, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od3_162 :
    m9t07p_02bbabb_odBoxOk 3
      ⟨3451, 3579, 128, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od3_163 :
    m9t07p_02bbabb_odBoxOk 3
      ⟨3579, 3707, 128, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od3_164 :
    m9t07p_02bbabb_odBoxOk 3
      ⟨3707, 3835, 128, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od3_165 :
    m9t07p_02bbabb_odBoxOk 3
      ⟨3835, 3963, 128, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od3_166 :
    m9t07p_02bbabb_odBoxOk 3
      ⟨3963, 4091, 128, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od3_167 :
    m9t07p_02bbabb_odBoxOk 3
      ⟨4091, 4219, 128, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od3_168 :
    m9t07p_02bbabb_odBoxOk 3
      ⟨4219, 4347, 128, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od3_169 :
    m9t07p_02bbabb_odBoxOk 3
      ⟨4347, 4475, 128, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od3_170 :
    m9t07p_02bbabb_odBoxOk 3
      ⟨4475, 4731, 128, 14, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od3_171 :
    m9t07p_02bbabb_odBoxOk 3
      ⟨4731, 4987, 128, 12, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od3_172 :
    m9t07p_02bbabb_odBoxOk 3
      ⟨4987, 5243, 128, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od3_173 :
    m9t07p_02bbabb_odBoxOk 3
      ⟨5243, 5499, 128, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od3_174 :
    m9t07p_02bbabb_odBoxOk 3
      ⟨5499, 5755, 128, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od3_175 :
    m9t07p_02bbabb_odBoxOk 3
      ⟨11510, 11899, 256, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od3_176 :
    m9t07p_02bbabb_odBoxOk 3
      ⟨11899, 12288, 256, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od3_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07p_02bbabb_pPos m9t07p_02bbabb_pNeg m9t07p_02bbabb_pPosCol m9t07p_02bbabb_pNegCol
      4135 4136 11173 11174 8000 3
      48 1
      723 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07p_02bbabb_pPos m9t07p_02bbabb_pNeg m9t07p_02bbabb_pPosCol m9t07p_02bbabb_pNegCol
      4135 4136 11173 11174 8000 3
      48 1
      4 1 (m9t07p_02bbabb_od3_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od3_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od3_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od3_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od3_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od3_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od3_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od3_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od3_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od3_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od3_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od3_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od3_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od3_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od3_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od3_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od3_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od3_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od3_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od3_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od3_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od3_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od3_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od3_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od3_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od3_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od3_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od3_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od3_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od3_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od3_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od3_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od3_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od3_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od3_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od3_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od3_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od3_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od3_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od3_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od3_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od3_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od3_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od3_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od3_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od3_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od3_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od3_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od3_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od3_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od3_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od3_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od3_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od3_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od3_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od3_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od3_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od3_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od3_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od3_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od3_59 <|
  hr
private theorem m9t07p_02bbabb_od3_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07p_02bbabb_pPos m9t07p_02bbabb_pNeg m9t07p_02bbabb_pPosCol m9t07p_02bbabb_pNegCol
      4135 4136 11173 11174 8000 3
      48 1
      1299 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07p_02bbabb_pPos m9t07p_02bbabb_pNeg m9t07p_02bbabb_pPosCol m9t07p_02bbabb_pNegCol
      4135 4136 11173 11174 8000 3
      48 1
      723 128 (m9t07p_02bbabb_od3_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od3_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od3_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od3_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od3_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od3_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od3_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od3_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od3_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od3_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od3_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od3_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od3_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od3_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od3_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od3_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od3_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od3_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od3_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od3_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od3_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od3_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od3_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od3_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od3_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od3_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od3_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od3_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od3_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od3_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od3_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od3_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od3_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od3_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od3_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od3_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od3_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od3_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od3_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od3_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od3_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od3_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od3_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od3_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od3_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od3_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od3_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od3_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od3_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od3_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od3_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od3_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od3_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od3_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od3_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od3_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od3_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od3_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od3_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od3_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od3_119 <|
  hr
private theorem m9t07p_02bbabb_od3_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07p_02bbabb_pPos m9t07p_02bbabb_pNeg m9t07p_02bbabb_pPosCol m9t07p_02bbabb_pNegCol
      4135 4136 11173 11174 8000 3
      48 1
      1299 128 m9t07p_02bbabb_od3_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od3_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od3_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od3_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od3_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od3_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od3_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od3_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od3_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od3_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od3_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od3_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od3_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od3_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od3_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od3_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od3_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od3_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od3_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od3_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od3_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od3_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od3_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od3_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od3_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od3_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od3_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od3_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od3_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od3_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od3_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od3_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od3_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od3_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od3_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od3_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od3_155 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od3_156 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od3_157 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od3_158 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od3_159 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od3_160 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od3_161 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od3_162 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od3_163 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od3_164 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od3_165 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od3_166 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od3_167 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od3_168 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od3_169 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od3_170 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od3_171 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od3_172 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od3_173 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od3_174 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od3_175 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od3_176 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m9t07p_02bbabb_od3_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07p_02bbabb_pPos m9t07p_02bbabb_pNeg m9t07p_02bbabb_pPosCol m9t07p_02bbabb_pNegCol
      4135 4136 11173 11174 8000 3
      48 1
      4 1 m9t07p_02bbabb_od3_boxes = true :=
  m9t07p_02bbabb_od3_ok_s0 <|
  m9t07p_02bbabb_od3_ok_s1 <|
  m9t07p_02bbabb_od3_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
