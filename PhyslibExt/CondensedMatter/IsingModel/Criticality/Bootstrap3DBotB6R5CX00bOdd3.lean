/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R5CX00bCore

/-!
# Mixed Odd Chunk 3 for `[0.517175,0.51735]x[1.3992,1.3993]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [3..3]` for `b6r5cx_00b` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b6r5cx_00b_od3_0 :
    b6r5cx_00b_odBoxOk 3
      ⟨128, 129, 32, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od3_1 :
    b6r5cx_00b_odBoxOk 3
      ⟨129, 130, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od3_2 :
    b6r5cx_00b_odBoxOk 3
      ⟨130, 131, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od3_3 :
    b6r5cx_00b_odBoxOk 3
      ⟨131, 132, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od3_4 :
    b6r5cx_00b_odBoxOk 3
      ⟨66, 67, 16, 44, 14, 4, true⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od3_5 :
    b6r5cx_00b_odBoxOk 3
      ⟨67, 68, 16, 44, 14, 4, true⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od3_6 :
    b6r5cx_00b_odBoxOk 3
      ⟨136, 137, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od3_7 :
    b6r5cx_00b_odBoxOk 3
      ⟨137, 138, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od3_8 :
    b6r5cx_00b_odBoxOk 3
      ⟨138, 139, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od3_9 :
    b6r5cx_00b_odBoxOk 3
      ⟨139, 140, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od3_10 :
    b6r5cx_00b_odBoxOk 3
      ⟨140, 141, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od3_11 :
    b6r5cx_00b_odBoxOk 3
      ⟨141, 142, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od3_12 :
    b6r5cx_00b_odBoxOk 3
      ⟨142, 143, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od3_13 :
    b6r5cx_00b_odBoxOk 3
      ⟨143, 144, 32, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od3_14 :
    b6r5cx_00b_odBoxOk 3
      ⟨288, 289, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od3_15 :
    b6r5cx_00b_odBoxOk 3
      ⟨289, 290, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od3_16 :
    b6r5cx_00b_odBoxOk 3
      ⟨290, 291, 64, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od3_17 :
    b6r5cx_00b_odBoxOk 3
      ⟨582, 583, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od3_18 :
    b6r5cx_00b_odBoxOk 3
      ⟨583, 584, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od3_19 :
    b6r5cx_00b_odBoxOk 3
      ⟨584, 585, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od3_20 :
    b6r5cx_00b_odBoxOk 3
      ⟨585, 586, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od3_21 :
    b6r5cx_00b_odBoxOk 3
      ⟨586, 587, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od3_22 :
    b6r5cx_00b_odBoxOk 3
      ⟨587, 588, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od3_23 :
    b6r5cx_00b_odBoxOk 3
      ⟨588, 589, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od3_24 :
    b6r5cx_00b_odBoxOk 3
      ⟨589, 590, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od3_25 :
    b6r5cx_00b_odBoxOk 3
      ⟨590, 591, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od3_26 :
    b6r5cx_00b_odBoxOk 3
      ⟨591, 592, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od3_27 :
    b6r5cx_00b_odBoxOk 3
      ⟨592, 593, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od3_28 :
    b6r5cx_00b_odBoxOk 3
      ⟨593, 594, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od3_29 :
    b6r5cx_00b_odBoxOk 3
      ⟨594, 595, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od3_30 :
    b6r5cx_00b_odBoxOk 3
      ⟨595, 596, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od3_31 :
    b6r5cx_00b_odBoxOk 3
      ⟨596, 597, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od3_32 :
    b6r5cx_00b_odBoxOk 3
      ⟨597, 598, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od3_33 :
    b6r5cx_00b_odBoxOk 3
      ⟨598, 599, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od3_34 :
    b6r5cx_00b_odBoxOk 3
      ⟨599, 600, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od3_35 :
    b6r5cx_00b_odBoxOk 3
      ⟨600, 601, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od3_36 :
    b6r5cx_00b_odBoxOk 3
      ⟨601, 602, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od3_37 :
    b6r5cx_00b_odBoxOk 3
      ⟨602, 603, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od3_38 :
    b6r5cx_00b_odBoxOk 3
      ⟨603, 605, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od3_39 :
    b6r5cx_00b_odBoxOk 3
      ⟨605, 607, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od3_40 :
    b6r5cx_00b_odBoxOk 3
      ⟨607, 609, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od3_41 :
    b6r5cx_00b_odBoxOk 3
      ⟨609, 611, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od3_42 :
    b6r5cx_00b_odBoxOk 3
      ⟨611, 613, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od3_43 :
    b6r5cx_00b_odBoxOk 3
      ⟨613, 615, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od3_44 :
    b6r5cx_00b_odBoxOk 3
      ⟨615, 617, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od3_45 :
    b6r5cx_00b_odBoxOk 3
      ⟨617, 619, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od3_46 :
    b6r5cx_00b_odBoxOk 3
      ⟨619, 623, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od3_47 :
    b6r5cx_00b_odBoxOk 3
      ⟨623, 627, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od3_48 :
    b6r5cx_00b_odBoxOk 3
      ⟨627, 631, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od3_49 :
    b6r5cx_00b_odBoxOk 3
      ⟨631, 635, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od3_50 :
    b6r5cx_00b_odBoxOk 3
      ⟨635, 639, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od3_51 :
    b6r5cx_00b_odBoxOk 3
      ⟨639, 643, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od3_52 :
    b6r5cx_00b_odBoxOk 3
      ⟨643, 647, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od3_53 :
    b6r5cx_00b_odBoxOk 3
      ⟨647, 651, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od3_54 :
    b6r5cx_00b_odBoxOk 3
      ⟨651, 655, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od3_55 :
    b6r5cx_00b_odBoxOk 3
      ⟨655, 659, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od3_56 :
    b6r5cx_00b_odBoxOk 3
      ⟨659, 667, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od3_57 :
    b6r5cx_00b_odBoxOk 3
      ⟨667, 675, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od3_58 :
    b6r5cx_00b_odBoxOk 3
      ⟨675, 683, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od3_59 :
    b6r5cx_00b_odBoxOk 3
      ⟨683, 691, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od3_60 :
    b6r5cx_00b_odBoxOk 3
      ⟨691, 699, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od3_61 :
    b6r5cx_00b_odBoxOk 3
      ⟨699, 707, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od3_62 :
    b6r5cx_00b_odBoxOk 3
      ⟨707, 715, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od3_63 :
    b6r5cx_00b_odBoxOk 3
      ⟨715, 723, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od3_64 :
    b6r5cx_00b_odBoxOk 3
      ⟨723, 731, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od3_65 :
    b6r5cx_00b_odBoxOk 3
      ⟨731, 739, 128, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od3_66 :
    b6r5cx_00b_odBoxOk 3
      ⟨739, 747, 128, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od3_67 :
    b6r5cx_00b_odBoxOk 3
      ⟨747, 755, 128, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od3_68 :
    b6r5cx_00b_odBoxOk 3
      ⟨755, 763, 128, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od3_69 :
    b6r5cx_00b_odBoxOk 3
      ⟨763, 771, 128, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od3_70 :
    b6r5cx_00b_odBoxOk 3
      ⟨771, 779, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od3_71 :
    b6r5cx_00b_odBoxOk 3
      ⟨779, 787, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od3_72 :
    b6r5cx_00b_odBoxOk 3
      ⟨787, 795, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od3_73 :
    b6r5cx_00b_odBoxOk 3
      ⟨795, 803, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od3_74 :
    b6r5cx_00b_odBoxOk 3
      ⟨803, 811, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od3_75 :
    b6r5cx_00b_odBoxOk 3
      ⟨811, 819, 128, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od3_76 :
    b6r5cx_00b_odBoxOk 3
      ⟨819, 827, 128, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od3_77 :
    b6r5cx_00b_odBoxOk 3
      ⟨827, 835, 128, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od3_78 :
    b6r5cx_00b_odBoxOk 3
      ⟨835, 843, 128, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od3_79 :
    b6r5cx_00b_odBoxOk 3
      ⟨843, 851, 128, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od3_80 :
    b6r5cx_00b_odBoxOk 3
      ⟨851, 859, 128, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od3_81 :
    b6r5cx_00b_odBoxOk 3
      ⟨859, 867, 128, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od3_82 :
    b6r5cx_00b_odBoxOk 3
      ⟨867, 875, 128, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od3_83 :
    b6r5cx_00b_odBoxOk 3
      ⟨875, 883, 128, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od3_84 :
    b6r5cx_00b_odBoxOk 3
      ⟨883, 891, 128, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od3_85 :
    b6r5cx_00b_odBoxOk 3
      ⟨891, 899, 128, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od3_86 :
    b6r5cx_00b_odBoxOk 3
      ⟨899, 907, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od3_87 :
    b6r5cx_00b_odBoxOk 3
      ⟨907, 915, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od3_88 :
    b6r5cx_00b_odBoxOk 3
      ⟨915, 923, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od3_89 :
    b6r5cx_00b_odBoxOk 3
      ⟨923, 931, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od3_90 :
    b6r5cx_00b_odBoxOk 3
      ⟨931, 939, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od3_91 :
    b6r5cx_00b_odBoxOk 3
      ⟨939, 947, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od3_92 :
    b6r5cx_00b_odBoxOk 3
      ⟨947, 955, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od3_93 :
    b6r5cx_00b_odBoxOk 3
      ⟨955, 963, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od3_94 :
    b6r5cx_00b_odBoxOk 3
      ⟨963, 971, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od3_95 :
    b6r5cx_00b_odBoxOk 3
      ⟨971, 979, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od3_96 :
    b6r5cx_00b_odBoxOk 3
      ⟨979, 987, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od3_97 :
    b6r5cx_00b_odBoxOk 3
      ⟨987, 995, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od3_98 :
    b6r5cx_00b_odBoxOk 3
      ⟨995, 1003, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od3_99 :
    b6r5cx_00b_odBoxOk 3
      ⟨1003, 1011, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od3_100 :
    b6r5cx_00b_odBoxOk 3
      ⟨1011, 1019, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od3_101 :
    b6r5cx_00b_odBoxOk 3
      ⟨1019, 1027, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od3_102 :
    b6r5cx_00b_odBoxOk 3
      ⟨1027, 1035, 128, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od3_103 :
    b6r5cx_00b_odBoxOk 3
      ⟨1035, 1043, 128, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od3_104 :
    b6r5cx_00b_odBoxOk 3
      ⟨1043, 1047, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od3_105 :
    b6r5cx_00b_odBoxOk 3
      ⟨1047, 1051, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od3_106 :
    b6r5cx_00b_odBoxOk 3
      ⟨1051, 1055, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od3_107 :
    b6r5cx_00b_odBoxOk 3
      ⟨1055, 1059, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od3_108 :
    b6r5cx_00b_odBoxOk 3
      ⟨1059, 1063, 128, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od3_109 :
    b6r5cx_00b_odBoxOk 3
      ⟨1063, 1067, 128, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od3_110 :
    b6r5cx_00b_odBoxOk 3
      ⟨1067, 1071, 128, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od3_111 :
    b6r5cx_00b_odBoxOk 3
      ⟨1071, 1075, 128, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od3_112 :
    b6r5cx_00b_odBoxOk 3
      ⟨1075, 1079, 128, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od3_113 :
    b6r5cx_00b_odBoxOk 3
      ⟨1079, 1083, 128, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od3_114 :
    b6r5cx_00b_odBoxOk 3
      ⟨1083, 1087, 128, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od3_115 :
    b6r5cx_00b_odBoxOk 3
      ⟨1087, 1091, 128, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od3_116 :
    b6r5cx_00b_odBoxOk 3
      ⟨1091, 1093, 128, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od3_117 :
    b6r5cx_00b_odBoxOk 3
      ⟨1093, 1095, 128, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od3_118 :
    b6r5cx_00b_odBoxOk 3
      ⟨1095, 1097, 128, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od3_119 :
    b6r5cx_00b_odBoxOk 3
      ⟨1097, 1099, 128, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od3_120 :
    b6r5cx_00b_odBoxOk 3
      ⟨1099, 1101, 128, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od3_121 :
    b6r5cx_00b_odBoxOk 3
      ⟨1101, 1103, 128, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od3_122 :
    b6r5cx_00b_odBoxOk 3
      ⟨1103, 1105, 128, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od3_123 :
    b6r5cx_00b_odBoxOk 3
      ⟨1105, 1107, 128, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od3_124 :
    b6r5cx_00b_odBoxOk 3
      ⟨1107, 1109, 128, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od3_125 :
    b6r5cx_00b_odBoxOk 3
      ⟨1109, 1111, 128, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od3_126 :
    b6r5cx_00b_odBoxOk 3
      ⟨1111, 1113, 128, 40, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od3_127 :
    b6r5cx_00b_odBoxOk 3
      ⟨1113, 1115, 128, 40, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od3_128 :
    b6r5cx_00b_odBoxOk 3
      ⟨1115, 1117, 128, 40, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od3_129 :
    b6r5cx_00b_odBoxOk 3
      ⟨1117, 1119, 128, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od3_130 :
    b6r5cx_00b_odBoxOk 3
      ⟨1119, 1121, 128, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od3_131 :
    b6r5cx_00b_odBoxOk 3
      ⟨1121, 1123, 128, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od3_132 :
    b6r5cx_00b_odBoxOk 3
      ⟨1123, 1125, 128, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od3_133 :
    b6r5cx_00b_odBoxOk 3
      ⟨1125, 1127, 128, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od3_134 :
    b6r5cx_00b_odBoxOk 3
      ⟨1127, 1129, 128, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od3_135 :
    b6r5cx_00b_odBoxOk 3
      ⟨1129, 1131, 128, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od3_136 :
    b6r5cx_00b_odBoxOk 3
      ⟨1131, 1133, 128, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od3_137 :
    b6r5cx_00b_odBoxOk 3
      ⟨1133, 1135, 128, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od3_138 :
    b6r5cx_00b_odBoxOk 3
      ⟨1135, 1139, 128, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od3_139 :
    b6r5cx_00b_odBoxOk 3
      ⟨1139, 1143, 128, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od3_140 :
    b6r5cx_00b_odBoxOk 3
      ⟨1143, 1147, 128, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od3_141 :
    b6r5cx_00b_odBoxOk 3
      ⟨1147, 1151, 128, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od3_142 :
    b6r5cx_00b_odBoxOk 3
      ⟨1151, 1155, 128, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od3_143 :
    b6r5cx_00b_odBoxOk 3
      ⟨1155, 1159, 128, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od3_144 :
    b6r5cx_00b_odBoxOk 3
      ⟨1159, 1163, 128, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od3_145 :
    b6r5cx_00b_odBoxOk 3
      ⟨1163, 1167, 128, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od3_146 :
    b6r5cx_00b_odBoxOk 3
      ⟨1167, 1171, 128, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od3_147 :
    b6r5cx_00b_odBoxOk 3
      ⟨1171, 1179, 128, 39, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od3_148 :
    b6r5cx_00b_odBoxOk 3
      ⟨1179, 1187, 128, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od3_149 :
    b6r5cx_00b_odBoxOk 3
      ⟨1187, 1195, 128, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od3_150 :
    b6r5cx_00b_odBoxOk 3
      ⟨1195, 1203, 128, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od3_151 :
    b6r5cx_00b_odBoxOk 3
      ⟨1203, 1211, 128, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od3_152 :
    b6r5cx_00b_odBoxOk 3
      ⟨1211, 1219, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od3_153 :
    b6r5cx_00b_odBoxOk 3
      ⟨1219, 1227, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od3_154 :
    b6r5cx_00b_odBoxOk 3
      ⟨1227, 1235, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od3_155 :
    b6r5cx_00b_odBoxOk 3
      ⟨1235, 1243, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od3_156 :
    b6r5cx_00b_odBoxOk 3
      ⟨1243, 1251, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od3_157 :
    b6r5cx_00b_odBoxOk 3
      ⟨1251, 1259, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od3_158 :
    b6r5cx_00b_odBoxOk 3
      ⟨1259, 1267, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od3_159 :
    b6r5cx_00b_odBoxOk 3
      ⟨1267, 1283, 128, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od3_160 :
    b6r5cx_00b_odBoxOk 3
      ⟨1283, 1299, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od3_161 :
    b6r5cx_00b_odBoxOk 3
      ⟨1299, 1315, 128, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od3_162 :
    b6r5cx_00b_odBoxOk 3
      ⟨1315, 1331, 128, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od3_163 :
    b6r5cx_00b_odBoxOk 3
      ⟨1331, 1347, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od3_164 :
    b6r5cx_00b_odBoxOk 3
      ⟨1347, 1363, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od3_165 :
    b6r5cx_00b_odBoxOk 3
      ⟨1363, 1379, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od3_166 :
    b6r5cx_00b_odBoxOk 3
      ⟨1379, 1395, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od3_167 :
    b6r5cx_00b_odBoxOk 3
      ⟨1395, 1411, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od3_168 :
    b6r5cx_00b_odBoxOk 3
      ⟨1411, 1427, 128, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od3_169 :
    b6r5cx_00b_odBoxOk 3
      ⟨1427, 1443, 128, 37, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od3_170 :
    b6r5cx_00b_odBoxOk 3
      ⟨1443, 1459, 128, 37, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od3_171 :
    b6r5cx_00b_odBoxOk 3
      ⟨1459, 1475, 128, 37, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od3_172 :
    b6r5cx_00b_odBoxOk 3
      ⟨1475, 1491, 128, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od3_173 :
    b6r5cx_00b_odBoxOk 3
      ⟨1491, 1523, 128, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od3_174 :
    b6r5cx_00b_odBoxOk 3
      ⟨1523, 1555, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od3_175 :
    b6r5cx_00b_odBoxOk 3
      ⟨1555, 1587, 128, 36, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od3_176 :
    b6r5cx_00b_odBoxOk 3
      ⟨1587, 1619, 128, 36, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od3_177 :
    b6r5cx_00b_odBoxOk 3
      ⟨1619, 1651, 128, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od3_178 :
    b6r5cx_00b_odBoxOk 3
      ⟨1651, 1683, 128, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od3_179 :
    b6r5cx_00b_odBoxOk 3
      ⟨1683, 1715, 128, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od3_180 :
    b6r5cx_00b_odBoxOk 3
      ⟨1715, 1747, 128, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od3_181 :
    b6r5cx_00b_odBoxOk 3
      ⟨1747, 1779, 128, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od3_182 :
    b6r5cx_00b_odBoxOk 3
      ⟨1779, 1811, 128, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od3_183 :
    b6r5cx_00b_odBoxOk 3
      ⟨1811, 1843, 128, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od3_184 :
    b6r5cx_00b_odBoxOk 3
      ⟨1843, 1875, 128, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od3_185 :
    b6r5cx_00b_odBoxOk 3
      ⟨1875, 1907, 128, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od3_186 :
    b6r5cx_00b_odBoxOk 3
      ⟨1907, 1939, 128, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od3_187 :
    b6r5cx_00b_odBoxOk 3
      ⟨1939, 2003, 128, 33, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od3_188 :
    b6r5cx_00b_odBoxOk 3
      ⟨2003, 2067, 128, 33, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od3_189 :
    b6r5cx_00b_odBoxOk 3
      ⟨2067, 2131, 128, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od3_190 :
    b6r5cx_00b_odBoxOk 3
      ⟨2131, 2195, 128, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od3_191 :
    b6r5cx_00b_odBoxOk 3
      ⟨2195, 2259, 128, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od3_192 :
    b6r5cx_00b_odBoxOk 3
      ⟨2259, 2323, 128, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od3_193 :
    b6r5cx_00b_odBoxOk 3
      ⟨2323, 2387, 128, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od3_194 :
    b6r5cx_00b_odBoxOk 3
      ⟨2387, 2451, 128, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od3_195 :
    b6r5cx_00b_odBoxOk 3
      ⟨2451, 2515, 128, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od3_196 :
    b6r5cx_00b_odBoxOk 3
      ⟨2515, 2579, 128, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od3_197 :
    b6r5cx_00b_odBoxOk 3
      ⟨2579, 2643, 128, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od3_198 :
    b6r5cx_00b_odBoxOk 3
      ⟨2643, 2707, 128, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od3_199 :
    b6r5cx_00b_odBoxOk 3
      ⟨2707, 2771, 128, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od3_200 :
    b6r5cx_00b_odBoxOk 3
      ⟨2771, 2835, 128, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od3_201 :
    b6r5cx_00b_odBoxOk 3
      ⟨2835, 2899, 128, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od3_202 :
    b6r5cx_00b_odBoxOk 3
      ⟨2899, 2963, 128, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od3_203 :
    b6r5cx_00b_odBoxOk 3
      ⟨2963, 3091, 128, 25, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od3_204 :
    b6r5cx_00b_odBoxOk 3
      ⟨3091, 3219, 128, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od3_205 :
    b6r5cx_00b_odBoxOk 3
      ⟨3219, 3347, 128, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od3_206 :
    b6r5cx_00b_odBoxOk 3
      ⟨3347, 3475, 128, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od3_207 :
    b6r5cx_00b_odBoxOk 3
      ⟨3475, 3603, 128, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od3_208 :
    b6r5cx_00b_odBoxOk 3
      ⟨3603, 3731, 128, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od3_209 :
    b6r5cx_00b_odBoxOk 3
      ⟨3731, 3859, 128, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od3_210 :
    b6r5cx_00b_odBoxOk 3
      ⟨3859, 3987, 128, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od3_211 :
    b6r5cx_00b_odBoxOk 3
      ⟨3987, 4115, 128, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od3_212 :
    b6r5cx_00b_odBoxOk 3
      ⟨4115, 4243, 128, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od3_213 :
    b6r5cx_00b_odBoxOk 3
      ⟨4243, 4371, 128, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od3_214 :
    b6r5cx_00b_odBoxOk 3
      ⟨4371, 4499, 128, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od3_215 :
    b6r5cx_00b_odBoxOk 3
      ⟨4499, 4627, 128, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od3_216 :
    b6r5cx_00b_odBoxOk 3
      ⟨4627, 4755, 128, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od3_217 :
    b6r5cx_00b_odBoxOk 3
      ⟨4755, 4883, 128, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od3_218 :
    b6r5cx_00b_odBoxOk 3
      ⟨4883, 5011, 128, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od3_219 :
    b6r5cx_00b_odBoxOk 3
      ⟨5011, 5139, 128, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od3_220 :
    b6r5cx_00b_odBoxOk 3
      ⟨5139, 5267, 128, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od3_221 :
    b6r5cx_00b_odBoxOk 3
      ⟨5267, 5523, 128, 7, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od3_222 :
    b6r5cx_00b_odBoxOk 3
      ⟨5523, 5779, 128, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od3_223 :
    b6r5cx_00b_odBoxOk 3
      ⟨11558, 11923, 256, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od3_224 :
    b6r5cx_00b_odBoxOk 3
      ⟨11923, 12288, 256, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od3_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r5cx_00b_pPos b6r5cx_00b_pNeg b6r5cx_00b_pPosCol b6r5cx_00b_pNegCol
      20687 20694 55968 55972 40000 3
      48 1
      691 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r5cx_00b_pPos b6r5cx_00b_pNeg b6r5cx_00b_pPosCol b6r5cx_00b_pNegCol
      20687 20694 55968 55972 40000 3
      48 1
      4 1 (b6r5cx_00b_od3_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od3_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od3_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od3_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od3_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od3_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od3_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od3_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od3_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od3_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od3_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od3_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od3_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od3_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od3_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od3_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od3_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od3_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od3_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od3_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od3_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od3_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od3_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od3_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od3_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od3_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od3_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od3_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od3_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od3_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od3_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od3_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od3_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od3_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od3_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od3_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od3_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od3_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od3_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od3_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od3_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od3_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od3_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od3_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od3_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od3_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od3_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od3_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od3_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od3_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od3_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od3_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od3_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od3_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od3_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od3_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od3_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od3_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od3_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od3_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od3_59 <|
  hr
private theorem b6r5cx_00b_od3_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r5cx_00b_pPos b6r5cx_00b_pNeg b6r5cx_00b_pPosCol b6r5cx_00b_pNegCol
      20687 20694 55968 55972 40000 3
      48 1
      1099 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r5cx_00b_pPos b6r5cx_00b_pNeg b6r5cx_00b_pPosCol b6r5cx_00b_pNegCol
      20687 20694 55968 55972 40000 3
      48 1
      691 128 (b6r5cx_00b_od3_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od3_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od3_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od3_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od3_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od3_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od3_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od3_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od3_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od3_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od3_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od3_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od3_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od3_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od3_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od3_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od3_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od3_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od3_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od3_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od3_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od3_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od3_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od3_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od3_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od3_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od3_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od3_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od3_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od3_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od3_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od3_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od3_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od3_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od3_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od3_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od3_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od3_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od3_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od3_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od3_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od3_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od3_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od3_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od3_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od3_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od3_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od3_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od3_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od3_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od3_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od3_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od3_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od3_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od3_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od3_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od3_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od3_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od3_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od3_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od3_119 <|
  hr
private theorem b6r5cx_00b_od3_ok_s2 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r5cx_00b_pPos b6r5cx_00b_pNeg b6r5cx_00b_pPosCol b6r5cx_00b_pNegCol
      20687 20694 55968 55972 40000 3
      48 1
      1715 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r5cx_00b_pPos b6r5cx_00b_pNeg b6r5cx_00b_pPosCol b6r5cx_00b_pNegCol
      20687 20694 55968 55972 40000 3
      48 1
      1099 128 (b6r5cx_00b_od3_boxes_c2 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od3_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od3_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od3_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od3_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od3_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od3_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od3_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od3_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od3_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od3_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od3_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od3_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od3_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od3_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od3_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od3_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od3_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od3_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od3_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od3_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od3_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od3_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od3_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od3_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od3_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od3_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od3_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od3_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od3_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od3_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od3_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od3_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od3_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od3_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od3_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od3_155 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od3_156 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od3_157 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od3_158 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od3_159 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od3_160 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od3_161 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od3_162 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od3_163 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od3_164 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od3_165 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od3_166 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od3_167 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od3_168 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od3_169 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od3_170 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od3_171 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od3_172 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od3_173 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od3_174 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od3_175 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od3_176 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od3_177 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od3_178 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od3_179 <|
  hr
private theorem b6r5cx_00b_od3_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r5cx_00b_pPos b6r5cx_00b_pNeg b6r5cx_00b_pPosCol b6r5cx_00b_pNegCol
      20687 20694 55968 55972 40000 3
      48 1
      1715 128 b6r5cx_00b_od3_boxes_c3 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od3_180 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od3_181 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od3_182 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od3_183 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od3_184 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od3_185 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od3_186 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od3_187 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od3_188 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od3_189 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od3_190 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od3_191 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od3_192 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od3_193 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od3_194 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od3_195 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od3_196 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od3_197 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od3_198 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od3_199 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od3_200 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od3_201 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od3_202 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od3_203 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od3_204 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od3_205 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od3_206 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od3_207 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od3_208 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od3_209 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od3_210 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od3_211 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od3_212 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od3_213 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od3_214 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od3_215 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od3_216 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od3_217 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od3_218 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od3_219 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od3_220 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od3_221 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od3_222 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od3_223 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od3_224 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem b6r5cx_00b_od3_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r5cx_00b_pPos b6r5cx_00b_pNeg b6r5cx_00b_pPosCol b6r5cx_00b_pNegCol
      20687 20694 55968 55972 40000 3
      48 1
      4 1 b6r5cx_00b_od3_boxes = true :=
  b6r5cx_00b_od3_ok_s0 <|
  b6r5cx_00b_od3_ok_s1 <|
  b6r5cx_00b_od3_ok_s2 <|
  b6r5cx_00b_od3_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
