/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6S205bCore

/-!
# Mixed Odd Chunk 5 for `[0.51805,0.5184]x[1.3945,1.395]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [5..5]` for `b6s2_05b` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b6s2_05b_od5_0 :
    b6s2_05b_odBoxOk 5
      ⟨96, 97, 16, 42, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od5_1 :
    b6s2_05b_odBoxOk 5
      ⟨97, 98, 16, 42, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od5_2 :
    b6s2_05b_odBoxOk 5
      ⟨98, 99, 16, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od5_3 :
    b6s2_05b_odBoxOk 5
      ⟨198, 199, 32, 42, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od5_4 :
    b6s2_05b_odBoxOk 5
      ⟨199, 200, 32, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od5_5 :
    b6s2_05b_odBoxOk 5
      ⟨200, 201, 32, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od5_6 :
    b6s2_05b_odBoxOk 5
      ⟨201, 202, 32, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od5_7 :
    b6s2_05b_odBoxOk 5
      ⟨202, 203, 32, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od5_8 :
    b6s2_05b_odBoxOk 5
      ⟨203, 204, 32, 42, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od5_9 :
    b6s2_05b_odBoxOk 5
      ⟨408, 409, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od5_10 :
    b6s2_05b_odBoxOk 5
      ⟨409, 410, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od5_11 :
    b6s2_05b_odBoxOk 5
      ⟨410, 411, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od5_12 :
    b6s2_05b_odBoxOk 5
      ⟨411, 412, 64, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od5_13 :
    b6s2_05b_odBoxOk 5
      ⟨412, 413, 64, 42, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od5_14 :
    b6s2_05b_odBoxOk 5
      ⟨413, 414, 64, 42, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od5_15 :
    b6s2_05b_odBoxOk 5
      ⟨828, 829, 128, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od5_16 :
    b6s2_05b_odBoxOk 5
      ⟨829, 830, 128, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od5_17 :
    b6s2_05b_odBoxOk 5
      ⟨830, 831, 128, 42, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od5_18 :
    b6s2_05b_odBoxOk 5
      ⟨831, 832, 128, 42, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od5_19 :
    b6s2_05b_odBoxOk 5
      ⟨832, 833, 128, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od5_20 :
    b6s2_05b_odBoxOk 5
      ⟨833, 834, 128, 42, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od5_21 :
    b6s2_05b_odBoxOk 5
      ⟨834, 835, 128, 42, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od5_22 :
    b6s2_05b_odBoxOk 5
      ⟨835, 836, 128, 42, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od5_23 :
    b6s2_05b_odBoxOk 5
      ⟨836, 837, 128, 42, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od5_24 :
    b6s2_05b_odBoxOk 5
      ⟨837, 838, 128, 42, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od5_25 :
    b6s2_05b_odBoxOk 5
      ⟨838, 839, 128, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od5_26 :
    b6s2_05b_odBoxOk 5
      ⟨839, 840, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od5_27 :
    b6s2_05b_odBoxOk 5
      ⟨840, 841, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od5_28 :
    b6s2_05b_odBoxOk 5
      ⟨841, 842, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od5_29 :
    b6s2_05b_odBoxOk 5
      ⟨842, 843, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od5_30 :
    b6s2_05b_odBoxOk 5
      ⟨843, 844, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od5_31 :
    b6s2_05b_odBoxOk 5
      ⟨844, 845, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od5_32 :
    b6s2_05b_odBoxOk 5
      ⟨845, 846, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od5_33 :
    b6s2_05b_odBoxOk 5
      ⟨846, 847, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od5_34 :
    b6s2_05b_odBoxOk 5
      ⟨847, 848, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od5_35 :
    b6s2_05b_odBoxOk 5
      ⟨848, 849, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od5_36 :
    b6s2_05b_odBoxOk 5
      ⟨849, 850, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od5_37 :
    b6s2_05b_odBoxOk 5
      ⟨850, 851, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od5_38 :
    b6s2_05b_odBoxOk 5
      ⟨851, 852, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od5_39 :
    b6s2_05b_odBoxOk 5
      ⟨852, 853, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od5_40 :
    b6s2_05b_odBoxOk 5
      ⟨853, 854, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od5_41 :
    b6s2_05b_odBoxOk 5
      ⟨854, 855, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od5_42 :
    b6s2_05b_odBoxOk 5
      ⟨855, 856, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od5_43 :
    b6s2_05b_odBoxOk 5
      ⟨428, 429, 64, 42, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od5_44 :
    b6s2_05b_odBoxOk 5
      ⟨429, 430, 64, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od5_45 :
    b6s2_05b_odBoxOk 5
      ⟨430, 431, 64, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od5_46 :
    b6s2_05b_odBoxOk 5
      ⟨431, 432, 64, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od5_47 :
    b6s2_05b_odBoxOk 5
      ⟨432, 433, 64, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od5_48 :
    b6s2_05b_odBoxOk 5
      ⟨433, 434, 64, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od5_49 :
    b6s2_05b_odBoxOk 5
      ⟨434, 435, 64, 42, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od5_50 :
    b6s2_05b_odBoxOk 5
      ⟨870, 871, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od5_51 :
    b6s2_05b_odBoxOk 5
      ⟨871, 872, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od5_52 :
    b6s2_05b_odBoxOk 5
      ⟨872, 873, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od5_53 :
    b6s2_05b_odBoxOk 5
      ⟨873, 874, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od5_54 :
    b6s2_05b_odBoxOk 5
      ⟨874, 875, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od5_55 :
    b6s2_05b_odBoxOk 5
      ⟨875, 876, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od5_56 :
    b6s2_05b_odBoxOk 5
      ⟨876, 877, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od5_57 :
    b6s2_05b_odBoxOk 5
      ⟨877, 878, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od5_58 :
    b6s2_05b_odBoxOk 5
      ⟨878, 879, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od5_59 :
    b6s2_05b_odBoxOk 5
      ⟨879, 880, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od5_60 :
    b6s2_05b_odBoxOk 5
      ⟨880, 881, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od5_61 :
    b6s2_05b_odBoxOk 5
      ⟨881, 882, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od5_62 :
    b6s2_05b_odBoxOk 5
      ⟨882, 883, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od5_63 :
    b6s2_05b_odBoxOk 5
      ⟨883, 884, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od5_64 :
    b6s2_05b_odBoxOk 5
      ⟨884, 885, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od5_65 :
    b6s2_05b_odBoxOk 5
      ⟨885, 886, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od5_66 :
    b6s2_05b_odBoxOk 5
      ⟨886, 887, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od5_67 :
    b6s2_05b_odBoxOk 5
      ⟨887, 888, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od5_68 :
    b6s2_05b_odBoxOk 5
      ⟨888, 889, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od5_69 :
    b6s2_05b_odBoxOk 5
      ⟨889, 890, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od5_70 :
    b6s2_05b_odBoxOk 5
      ⟨890, 891, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od5_71 :
    b6s2_05b_odBoxOk 5
      ⟨891, 892, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od5_72 :
    b6s2_05b_odBoxOk 5
      ⟨892, 893, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od5_73 :
    b6s2_05b_odBoxOk 5
      ⟨893, 894, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od5_74 :
    b6s2_05b_odBoxOk 5
      ⟨894, 895, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od5_75 :
    b6s2_05b_odBoxOk 5
      ⟨895, 896, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od5_76 :
    b6s2_05b_odBoxOk 5
      ⟨896, 897, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od5_77 :
    b6s2_05b_odBoxOk 5
      ⟨897, 898, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od5_78 :
    b6s2_05b_odBoxOk 5
      ⟨898, 899, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od5_79 :
    b6s2_05b_odBoxOk 5
      ⟨899, 900, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od5_80 :
    b6s2_05b_odBoxOk 5
      ⟨450, 451, 64, 41, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od5_81 :
    b6s2_05b_odBoxOk 5
      ⟨451, 452, 64, 41, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od5_82 :
    b6s2_05b_odBoxOk 5
      ⟨452, 453, 64, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od5_83 :
    b6s2_05b_odBoxOk 5
      ⟨453, 454, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od5_84 :
    b6s2_05b_odBoxOk 5
      ⟨454, 455, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od5_85 :
    b6s2_05b_odBoxOk 5
      ⟨455, 456, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od5_86 :
    b6s2_05b_odBoxOk 5
      ⟨456, 457, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od5_87 :
    b6s2_05b_odBoxOk 5
      ⟨457, 458, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od5_88 :
    b6s2_05b_odBoxOk 5
      ⟨458, 459, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od5_89 :
    b6s2_05b_odBoxOk 5
      ⟨459, 461, 64, 41, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od5_90 :
    b6s2_05b_odBoxOk 5
      ⟨461, 463, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od5_91 :
    b6s2_05b_odBoxOk 5
      ⟨463, 465, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od5_92 :
    b6s2_05b_odBoxOk 5
      ⟨465, 467, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od5_93 :
    b6s2_05b_odBoxOk 5
      ⟨467, 469, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od5_94 :
    b6s2_05b_odBoxOk 5
      ⟨469, 471, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od5_95 :
    b6s2_05b_odBoxOk 5
      ⟨471, 473, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od5_96 :
    b6s2_05b_odBoxOk 5
      ⟨473, 475, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od5_97 :
    b6s2_05b_odBoxOk 5
      ⟨475, 477, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od5_98 :
    b6s2_05b_odBoxOk 5
      ⟨477, 481, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od5_99 :
    b6s2_05b_odBoxOk 5
      ⟨481, 485, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od5_100 :
    b6s2_05b_odBoxOk 5
      ⟨485, 489, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od5_101 :
    b6s2_05b_odBoxOk 5
      ⟨489, 493, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od5_102 :
    b6s2_05b_odBoxOk 5
      ⟨493, 497, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od5_103 :
    b6s2_05b_odBoxOk 5
      ⟨497, 501, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od5_104 :
    b6s2_05b_odBoxOk 5
      ⟨501, 505, 64, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od5_105 :
    b6s2_05b_odBoxOk 5
      ⟨505, 509, 64, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od5_106 :
    b6s2_05b_odBoxOk 5
      ⟨509, 513, 64, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od5_107 :
    b6s2_05b_odBoxOk 5
      ⟨513, 521, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od5_108 :
    b6s2_05b_odBoxOk 5
      ⟨521, 529, 64, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od5_109 :
    b6s2_05b_odBoxOk 5
      ⟨529, 537, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od5_110 :
    b6s2_05b_odBoxOk 5
      ⟨537, 545, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od5_111 :
    b6s2_05b_odBoxOk 5
      ⟨545, 553, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od5_112 :
    b6s2_05b_odBoxOk 5
      ⟨553, 561, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od5_113 :
    b6s2_05b_odBoxOk 5
      ⟨561, 569, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od5_114 :
    b6s2_05b_odBoxOk 5
      ⟨569, 577, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od5_115 :
    b6s2_05b_odBoxOk 5
      ⟨577, 585, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od5_116 :
    b6s2_05b_odBoxOk 5
      ⟨585, 593, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od5_117 :
    b6s2_05b_odBoxOk 5
      ⟨593, 609, 64, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od5_118 :
    b6s2_05b_odBoxOk 5
      ⟨609, 625, 64, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od5_119 :
    b6s2_05b_odBoxOk 5
      ⟨625, 641, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od5_120 :
    b6s2_05b_odBoxOk 5
      ⟨641, 657, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od5_121 :
    b6s2_05b_odBoxOk 5
      ⟨657, 673, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od5_122 :
    b6s2_05b_odBoxOk 5
      ⟨673, 689, 64, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od5_123 :
    b6s2_05b_odBoxOk 5
      ⟨689, 705, 64, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od5_124 :
    b6s2_05b_odBoxOk 5
      ⟨705, 721, 64, 37, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od5_125 :
    b6s2_05b_odBoxOk 5
      ⟨721, 737, 64, 37, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od5_126 :
    b6s2_05b_odBoxOk 5
      ⟨737, 753, 64, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od5_127 :
    b6s2_05b_odBoxOk 5
      ⟨753, 769, 64, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od5_128 :
    b6s2_05b_odBoxOk 5
      ⟨769, 785, 64, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od5_129 :
    b6s2_05b_odBoxOk 5
      ⟨785, 801, 64, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od5_130 :
    b6s2_05b_odBoxOk 5
      ⟨801, 817, 64, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od5_131 :
    b6s2_05b_odBoxOk 5
      ⟨817, 849, 64, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od5_132 :
    b6s2_05b_odBoxOk 5
      ⟨849, 881, 64, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od5_133 :
    b6s2_05b_odBoxOk 5
      ⟨881, 913, 64, 35, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od5_134 :
    b6s2_05b_odBoxOk 5
      ⟨913, 945, 64, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od5_135 :
    b6s2_05b_odBoxOk 5
      ⟨945, 977, 64, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od5_136 :
    b6s2_05b_odBoxOk 5
      ⟨977, 1009, 64, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od5_137 :
    b6s2_05b_odBoxOk 5
      ⟨1009, 1041, 64, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od5_138 :
    b6s2_05b_odBoxOk 5
      ⟨1041, 1073, 64, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od5_139 :
    b6s2_05b_odBoxOk 5
      ⟨1073, 1105, 64, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od5_140 :
    b6s2_05b_odBoxOk 5
      ⟨1105, 1137, 64, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od5_141 :
    b6s2_05b_odBoxOk 5
      ⟨1137, 1169, 64, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od5_142 :
    b6s2_05b_odBoxOk 5
      ⟨1169, 1201, 64, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od5_143 :
    b6s2_05b_odBoxOk 5
      ⟨1201, 1233, 64, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od5_144 :
    b6s2_05b_odBoxOk 5
      ⟨1233, 1265, 64, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od5_145 :
    b6s2_05b_odBoxOk 5
      ⟨1265, 1297, 64, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od5_146 :
    b6s2_05b_odBoxOk 5
      ⟨1297, 1361, 64, 28, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od5_147 :
    b6s2_05b_odBoxOk 5
      ⟨1361, 1425, 64, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od5_148 :
    b6s2_05b_odBoxOk 5
      ⟨1425, 1489, 64, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od5_149 :
    b6s2_05b_odBoxOk 5
      ⟨1489, 1553, 64, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od5_150 :
    b6s2_05b_odBoxOk 5
      ⟨1553, 1617, 64, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od5_151 :
    b6s2_05b_odBoxOk 5
      ⟨1617, 1681, 64, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od5_152 :
    b6s2_05b_odBoxOk 5
      ⟨1681, 1745, 64, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od5_153 :
    b6s2_05b_odBoxOk 5
      ⟨1745, 1809, 64, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od5_154 :
    b6s2_05b_odBoxOk 5
      ⟨1809, 1873, 64, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od5_155 :
    b6s2_05b_odBoxOk 5
      ⟨1873, 1937, 64, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od5_156 :
    b6s2_05b_odBoxOk 5
      ⟨1937, 2001, 64, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od5_157 :
    b6s2_05b_odBoxOk 5
      ⟨2001, 2065, 64, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od5_158 :
    b6s2_05b_odBoxOk 5
      ⟨2065, 2129, 64, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od5_159 :
    b6s2_05b_odBoxOk 5
      ⟨2129, 2257, 64, 15, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od5_160 :
    b6s2_05b_odBoxOk 5
      ⟨2257, 2385, 64, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od5_161 :
    b6s2_05b_odBoxOk 5
      ⟨2385, 2513, 64, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od5_162 :
    b6s2_05b_odBoxOk 5
      ⟨2513, 2641, 64, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od5_163 :
    b6s2_05b_odBoxOk 5
      ⟨2641, 2769, 64, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od5_164 :
    b6s2_05b_odBoxOk 5
      ⟨2769, 2897, 64, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od5_165 :
    b6s2_05b_odBoxOk 5
      ⟨2897, 3072, 64, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od5_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6s2_05b_pPos b6s2_05b_pNeg b6s2_05b_pPosCol b6s2_05b_pNegCol
      10361 10368 27890 27900 20000 5
      48 1
      880 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6s2_05b_pPos b6s2_05b_pNeg b6s2_05b_pPosCol b6s2_05b_pNegCol
      10361 10368 27890 27900 20000 5
      48 1
      6 1 (b6s2_05b_od5_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od5_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od5_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od5_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od5_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od5_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od5_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od5_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od5_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od5_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od5_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od5_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od5_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od5_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od5_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od5_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od5_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od5_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od5_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od5_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od5_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od5_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od5_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od5_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od5_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od5_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od5_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od5_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od5_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od5_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od5_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od5_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od5_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od5_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od5_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od5_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od5_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od5_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od5_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od5_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od5_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od5_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od5_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od5_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od5_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od5_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od5_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od5_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od5_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od5_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od5_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od5_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od5_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od5_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od5_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od5_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od5_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od5_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od5_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od5_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od5_59 <|
  hr
private theorem b6s2_05b_od5_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6s2_05b_pPos b6s2_05b_pNeg b6s2_05b_pPosCol b6s2_05b_pNegCol
      10361 10368 27890 27900 20000 5
      48 1
      641 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6s2_05b_pPos b6s2_05b_pNeg b6s2_05b_pPosCol b6s2_05b_pNegCol
      10361 10368 27890 27900 20000 5
      48 1
      880 128 (b6s2_05b_od5_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od5_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od5_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od5_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od5_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od5_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od5_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od5_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od5_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od5_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od5_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od5_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od5_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od5_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od5_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od5_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od5_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od5_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od5_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od5_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od5_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od5_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od5_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od5_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od5_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od5_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od5_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od5_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od5_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od5_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od5_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od5_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od5_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od5_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od5_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od5_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od5_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od5_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od5_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od5_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od5_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od5_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od5_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od5_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od5_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od5_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od5_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od5_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od5_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od5_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od5_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od5_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od5_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od5_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od5_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od5_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od5_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od5_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od5_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od5_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od5_119 <|
  hr
private theorem b6s2_05b_od5_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6s2_05b_pPos b6s2_05b_pNeg b6s2_05b_pPosCol b6s2_05b_pNegCol
      10361 10368 27890 27900 20000 5
      48 1
      641 64 b6s2_05b_od5_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od5_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od5_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od5_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od5_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od5_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od5_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od5_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od5_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od5_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od5_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od5_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od5_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od5_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od5_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od5_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od5_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od5_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od5_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od5_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od5_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od5_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od5_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od5_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od5_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od5_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od5_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od5_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od5_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od5_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od5_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od5_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od5_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od5_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od5_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od5_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od5_155 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od5_156 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od5_157 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od5_158 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od5_159 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od5_160 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od5_161 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od5_162 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od5_163 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od5_164 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od5_165 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem b6s2_05b_od5_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6s2_05b_pPos b6s2_05b_pNeg b6s2_05b_pPosCol b6s2_05b_pNegCol
      10361 10368 27890 27900 20000 5
      48 1
      6 1 b6s2_05b_od5_boxes = true :=
  b6s2_05b_od5_ok_s0 <|
  b6s2_05b_od5_ok_s1 <|
  b6s2_05b_od5_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
