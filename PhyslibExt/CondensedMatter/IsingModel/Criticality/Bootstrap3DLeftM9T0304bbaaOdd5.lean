/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T0304bbaaCore

/-!
# Mixed Odd Chunk 5 for `[0.51675,0.516875]x[1.388,1.38825]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [5..5]` for `m9t03_04bbaa` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9t03_04bbaa_od5_0 :
    m9t03_04bbaa_odBoxOk 5
      ⟨96, 97, 16, 42, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaa_od5_1 :
    m9t03_04bbaa_odBoxOk 5
      ⟨97, 98, 16, 42, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaa_od5_2 :
    m9t03_04bbaa_odBoxOk 5
      ⟨98, 99, 16, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaa_od5_3 :
    m9t03_04bbaa_odBoxOk 5
      ⟨198, 199, 32, 42, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaa_od5_4 :
    m9t03_04bbaa_odBoxOk 5
      ⟨199, 200, 32, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaa_od5_5 :
    m9t03_04bbaa_odBoxOk 5
      ⟨200, 201, 32, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaa_od5_6 :
    m9t03_04bbaa_odBoxOk 5
      ⟨201, 202, 32, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaa_od5_7 :
    m9t03_04bbaa_odBoxOk 5
      ⟨202, 203, 32, 42, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaa_od5_8 :
    m9t03_04bbaa_odBoxOk 5
      ⟨406, 407, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaa_od5_9 :
    m9t03_04bbaa_odBoxOk 5
      ⟨407, 408, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaa_od5_10 :
    m9t03_04bbaa_odBoxOk 5
      ⟨408, 409, 64, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaa_od5_11 :
    m9t03_04bbaa_odBoxOk 5
      ⟨409, 410, 64, 42, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaa_od5_12 :
    m9t03_04bbaa_odBoxOk 5
      ⟨410, 411, 64, 42, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaa_od5_13 :
    m9t03_04bbaa_odBoxOk 5
      ⟨822, 823, 128, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaa_od5_14 :
    m9t03_04bbaa_odBoxOk 5
      ⟨823, 824, 128, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaa_od5_15 :
    m9t03_04bbaa_odBoxOk 5
      ⟨824, 825, 128, 42, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaa_od5_16 :
    m9t03_04bbaa_odBoxOk 5
      ⟨825, 826, 128, 42, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaa_od5_17 :
    m9t03_04bbaa_odBoxOk 5
      ⟨826, 827, 128, 42, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaa_od5_18 :
    m9t03_04bbaa_odBoxOk 5
      ⟨827, 828, 128, 42, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaa_od5_19 :
    m9t03_04bbaa_odBoxOk 5
      ⟨828, 829, 128, 42, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaa_od5_20 :
    m9t03_04bbaa_odBoxOk 5
      ⟨829, 830, 128, 42, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaa_od5_21 :
    m9t03_04bbaa_odBoxOk 5
      ⟨830, 831, 128, 42, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaa_od5_22 :
    m9t03_04bbaa_odBoxOk 5
      ⟨831, 832, 128, 42, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaa_od5_23 :
    m9t03_04bbaa_odBoxOk 5
      ⟨832, 833, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaa_od5_24 :
    m9t03_04bbaa_odBoxOk 5
      ⟨833, 834, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaa_od5_25 :
    m9t03_04bbaa_odBoxOk 5
      ⟨834, 835, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaa_od5_26 :
    m9t03_04bbaa_odBoxOk 5
      ⟨835, 836, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaa_od5_27 :
    m9t03_04bbaa_odBoxOk 5
      ⟨836, 837, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaa_od5_28 :
    m9t03_04bbaa_odBoxOk 5
      ⟨837, 838, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaa_od5_29 :
    m9t03_04bbaa_odBoxOk 5
      ⟨838, 839, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaa_od5_30 :
    m9t03_04bbaa_odBoxOk 5
      ⟨839, 840, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaa_od5_31 :
    m9t03_04bbaa_odBoxOk 5
      ⟨840, 841, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaa_od5_32 :
    m9t03_04bbaa_odBoxOk 5
      ⟨841, 842, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaa_od5_33 :
    m9t03_04bbaa_odBoxOk 5
      ⟨842, 843, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaa_od5_34 :
    m9t03_04bbaa_odBoxOk 5
      ⟨843, 845, 128, 42, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaa_od5_35 :
    m9t03_04bbaa_odBoxOk 5
      ⟨845, 847, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaa_od5_36 :
    m9t03_04bbaa_odBoxOk 5
      ⟨847, 849, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaa_od5_37 :
    m9t03_04bbaa_odBoxOk 5
      ⟨849, 851, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaa_od5_38 :
    m9t03_04bbaa_odBoxOk 5
      ⟨851, 853, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaa_od5_39 :
    m9t03_04bbaa_odBoxOk 5
      ⟨853, 855, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaa_od5_40 :
    m9t03_04bbaa_odBoxOk 5
      ⟨855, 857, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaa_od5_41 :
    m9t03_04bbaa_odBoxOk 5
      ⟨857, 859, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaa_od5_42 :
    m9t03_04bbaa_odBoxOk 5
      ⟨859, 861, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaa_od5_43 :
    m9t03_04bbaa_odBoxOk 5
      ⟨861, 863, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaa_od5_44 :
    m9t03_04bbaa_odBoxOk 5
      ⟨863, 865, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaa_od5_45 :
    m9t03_04bbaa_odBoxOk 5
      ⟨865, 867, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaa_od5_46 :
    m9t03_04bbaa_odBoxOk 5
      ⟨867, 869, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaa_od5_47 :
    m9t03_04bbaa_odBoxOk 5
      ⟨869, 871, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaa_od5_48 :
    m9t03_04bbaa_odBoxOk 5
      ⟨871, 873, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaa_od5_49 :
    m9t03_04bbaa_odBoxOk 5
      ⟨873, 874, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaa_od5_50 :
    m9t03_04bbaa_odBoxOk 5
      ⟨874, 875, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaa_od5_51 :
    m9t03_04bbaa_odBoxOk 5
      ⟨875, 876, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaa_od5_52 :
    m9t03_04bbaa_odBoxOk 5
      ⟨876, 877, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaa_od5_53 :
    m9t03_04bbaa_odBoxOk 5
      ⟨877, 878, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaa_od5_54 :
    m9t03_04bbaa_odBoxOk 5
      ⟨878, 879, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaa_od5_55 :
    m9t03_04bbaa_odBoxOk 5
      ⟨879, 880, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaa_od5_56 :
    m9t03_04bbaa_odBoxOk 5
      ⟨880, 881, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaa_od5_57 :
    m9t03_04bbaa_odBoxOk 5
      ⟨881, 882, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaa_od5_58 :
    m9t03_04bbaa_odBoxOk 5
      ⟨882, 883, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaa_od5_59 :
    m9t03_04bbaa_odBoxOk 5
      ⟨883, 884, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaa_od5_60 :
    m9t03_04bbaa_odBoxOk 5
      ⟨884, 885, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaa_od5_61 :
    m9t03_04bbaa_odBoxOk 5
      ⟨885, 886, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaa_od5_62 :
    m9t03_04bbaa_odBoxOk 5
      ⟨886, 887, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaa_od5_63 :
    m9t03_04bbaa_odBoxOk 5
      ⟨887, 888, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaa_od5_64 :
    m9t03_04bbaa_odBoxOk 5
      ⟨888, 889, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaa_od5_65 :
    m9t03_04bbaa_odBoxOk 5
      ⟨889, 890, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaa_od5_66 :
    m9t03_04bbaa_odBoxOk 5
      ⟨890, 891, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaa_od5_67 :
    m9t03_04bbaa_odBoxOk 5
      ⟨891, 892, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaa_od5_68 :
    m9t03_04bbaa_odBoxOk 5
      ⟨892, 893, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaa_od5_69 :
    m9t03_04bbaa_odBoxOk 5
      ⟨893, 894, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaa_od5_70 :
    m9t03_04bbaa_odBoxOk 5
      ⟨894, 895, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaa_od5_71 :
    m9t03_04bbaa_odBoxOk 5
      ⟨895, 896, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaa_od5_72 :
    m9t03_04bbaa_odBoxOk 5
      ⟨448, 449, 64, 41, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaa_od5_73 :
    m9t03_04bbaa_odBoxOk 5
      ⟨449, 450, 64, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaa_od5_74 :
    m9t03_04bbaa_odBoxOk 5
      ⟨450, 451, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaa_od5_75 :
    m9t03_04bbaa_odBoxOk 5
      ⟨451, 452, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaa_od5_76 :
    m9t03_04bbaa_odBoxOk 5
      ⟨452, 453, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaa_od5_77 :
    m9t03_04bbaa_odBoxOk 5
      ⟨453, 454, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaa_od5_78 :
    m9t03_04bbaa_odBoxOk 5
      ⟨454, 455, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaa_od5_79 :
    m9t03_04bbaa_odBoxOk 5
      ⟨455, 456, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaa_od5_80 :
    m9t03_04bbaa_odBoxOk 5
      ⟨228, 229, 32, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaa_od5_81 :
    m9t03_04bbaa_odBoxOk 5
      ⟨229, 230, 32, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaa_od5_82 :
    m9t03_04bbaa_odBoxOk 5
      ⟨230, 231, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaa_od5_83 :
    m9t03_04bbaa_odBoxOk 5
      ⟨231, 232, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaa_od5_84 :
    m9t03_04bbaa_odBoxOk 5
      ⟨232, 233, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaa_od5_85 :
    m9t03_04bbaa_odBoxOk 5
      ⟨233, 234, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaa_od5_86 :
    m9t03_04bbaa_odBoxOk 5
      ⟨234, 235, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaa_od5_87 :
    m9t03_04bbaa_odBoxOk 5
      ⟨235, 236, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaa_od5_88 :
    m9t03_04bbaa_odBoxOk 5
      ⟨118, 119, 16, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaa_od5_89 :
    m9t03_04bbaa_odBoxOk 5
      ⟨119, 120, 16, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaa_od5_90 :
    m9t03_04bbaa_odBoxOk 5
      ⟨120, 121, 16, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaa_od5_91 :
    m9t03_04bbaa_odBoxOk 5
      ⟨121, 122, 16, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaa_od5_92 :
    m9t03_04bbaa_odBoxOk 5
      ⟨122, 123, 16, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaa_od5_93 :
    m9t03_04bbaa_odBoxOk 5
      ⟨123, 124, 16, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaa_od5_94 :
    m9t03_04bbaa_odBoxOk 5
      ⟨124, 125, 16, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaa_od5_95 :
    m9t03_04bbaa_odBoxOk 5
      ⟨125, 126, 16, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaa_od5_96 :
    m9t03_04bbaa_odBoxOk 5
      ⟨63, 64, 8, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaa_od5_97 :
    m9t03_04bbaa_odBoxOk 5
      ⟨64, 65, 8, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaa_od5_98 :
    m9t03_04bbaa_odBoxOk 5
      ⟨65, 66, 8, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaa_od5_99 :
    m9t03_04bbaa_odBoxOk 5
      ⟨66, 67, 8, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaa_od5_100 :
    m9t03_04bbaa_odBoxOk 5
      ⟨67, 68, 8, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaa_od5_101 :
    m9t03_04bbaa_odBoxOk 5
      ⟨68, 69, 8, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaa_od5_102 :
    m9t03_04bbaa_odBoxOk 5
      ⟨69, 70, 8, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaa_od5_103 :
    m9t03_04bbaa_odBoxOk 5
      ⟨70, 71, 8, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaa_od5_104 :
    m9t03_04bbaa_odBoxOk 5
      ⟨71, 72, 8, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaa_od5_105 :
    m9t03_04bbaa_odBoxOk 5
      ⟨36, 37, 4, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaa_od5_106 :
    m9t03_04bbaa_odBoxOk 5
      ⟨37, 38, 4, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaa_od5_107 :
    m9t03_04bbaa_odBoxOk 5
      ⟨38, 39, 4, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaa_od5_108 :
    m9t03_04bbaa_odBoxOk 5
      ⟨39, 40, 4, 39, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaa_od5_109 :
    m9t03_04bbaa_odBoxOk 5
      ⟨40, 41, 4, 38, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaa_od5_110 :
    m9t03_04bbaa_odBoxOk 5
      ⟨41, 42, 4, 38, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaa_od5_111 :
    m9t03_04bbaa_odBoxOk 5
      ⟨42, 43, 4, 38, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaa_od5_112 :
    m9t03_04bbaa_odBoxOk 5
      ⟨43, 44, 4, 38, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaa_od5_113 :
    m9t03_04bbaa_odBoxOk 5
      ⟨44, 45, 4, 37, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaa_od5_114 :
    m9t03_04bbaa_odBoxOk 5
      ⟨45, 46, 4, 37, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaa_od5_115 :
    m9t03_04bbaa_odBoxOk 5
      ⟨46, 47, 4, 37, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaa_od5_116 :
    m9t03_04bbaa_odBoxOk 5
      ⟨47, 48, 4, 37, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaa_od5_117 :
    m9t03_04bbaa_odBoxOk 5
      ⟨48, 49, 4, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaa_od5_118 :
    m9t03_04bbaa_odBoxOk 5
      ⟨49, 51, 4, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaa_od5_119 :
    m9t03_04bbaa_odBoxOk 5
      ⟨51, 53, 4, 36, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaa_od5_120 :
    m9t03_04bbaa_odBoxOk 5
      ⟨53, 55, 4, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaa_od5_121 :
    m9t03_04bbaa_odBoxOk 5
      ⟨55, 57, 4, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaa_od5_122 :
    m9t03_04bbaa_odBoxOk 5
      ⟨57, 59, 4, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaa_od5_123 :
    m9t03_04bbaa_odBoxOk 5
      ⟨59, 61, 4, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaa_od5_124 :
    m9t03_04bbaa_odBoxOk 5
      ⟨61, 63, 4, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaa_od5_125 :
    m9t03_04bbaa_odBoxOk 5
      ⟨63, 65, 4, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaa_od5_126 :
    m9t03_04bbaa_odBoxOk 5
      ⟨65, 67, 4, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaa_od5_127 :
    m9t03_04bbaa_odBoxOk 5
      ⟨67, 69, 4, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaa_od5_128 :
    m9t03_04bbaa_odBoxOk 5
      ⟨69, 71, 4, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaa_od5_129 :
    m9t03_04bbaa_odBoxOk 5
      ⟨71, 73, 4, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaa_od5_130 :
    m9t03_04bbaa_odBoxOk 5
      ⟨73, 75, 4, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaa_od5_131 :
    m9t03_04bbaa_odBoxOk 5
      ⟨75, 77, 4, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaa_od5_132 :
    m9t03_04bbaa_odBoxOk 5
      ⟨77, 79, 4, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaa_od5_133 :
    m9t03_04bbaa_odBoxOk 5
      ⟨79, 81, 4, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaa_od5_134 :
    m9t03_04bbaa_odBoxOk 5
      ⟨81, 85, 4, 28, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaa_od5_135 :
    m9t03_04bbaa_odBoxOk 5
      ⟨85, 89, 4, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaa_od5_136 :
    m9t03_04bbaa_odBoxOk 5
      ⟨89, 93, 4, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaa_od5_137 :
    m9t03_04bbaa_odBoxOk 5
      ⟨93, 97, 4, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaa_od5_138 :
    m9t03_04bbaa_odBoxOk 5
      ⟨97, 101, 4, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaa_od5_139 :
    m9t03_04bbaa_odBoxOk 5
      ⟨101, 105, 4, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaa_od5_140 :
    m9t03_04bbaa_odBoxOk 5
      ⟨105, 109, 4, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaa_od5_141 :
    m9t03_04bbaa_odBoxOk 5
      ⟨109, 113, 4, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaa_od5_142 :
    m9t03_04bbaa_odBoxOk 5
      ⟨113, 117, 4, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaa_od5_143 :
    m9t03_04bbaa_odBoxOk 5
      ⟨117, 121, 4, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaa_od5_144 :
    m9t03_04bbaa_odBoxOk 5
      ⟨121, 125, 4, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaa_od5_145 :
    m9t03_04bbaa_odBoxOk 5
      ⟨125, 129, 4, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaa_od5_146 :
    m9t03_04bbaa_odBoxOk 5
      ⟨129, 133, 4, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaa_od5_147 :
    m9t03_04bbaa_odBoxOk 5
      ⟨133, 141, 4, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaa_od5_148 :
    m9t03_04bbaa_odBoxOk 5
      ⟨141, 149, 4, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaa_od5_149 :
    m9t03_04bbaa_odBoxOk 5
      ⟨149, 157, 4, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaa_od5_150 :
    m9t03_04bbaa_odBoxOk 5
      ⟨157, 165, 4, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaa_od5_151 :
    m9t03_04bbaa_odBoxOk 5
      ⟨165, 173, 4, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaa_od5_152 :
    m9t03_04bbaa_odBoxOk 5
      ⟨173, 181, 4, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaa_od5_153 :
    m9t03_04bbaa_odBoxOk 5
      ⟨181, 192, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaa_od5_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t03_04bbaa_pPos m9t03_04bbaa_pNeg m9t03_04bbaa_pPosCol m9t03_04bbaa_pNegCol
      4134 4135 11104 11106 8000 5
      48 1
      884 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t03_04bbaa_pPos m9t03_04bbaa_pNeg m9t03_04bbaa_pPosCol m9t03_04bbaa_pNegCol
      4134 4135 11104 11106 8000 5
      48 1
      6 1 (m9t03_04bbaa_od5_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaa_od5_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaa_od5_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaa_od5_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaa_od5_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaa_od5_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaa_od5_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaa_od5_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaa_od5_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaa_od5_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaa_od5_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaa_od5_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaa_od5_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaa_od5_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaa_od5_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaa_od5_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaa_od5_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaa_od5_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaa_od5_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaa_od5_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaa_od5_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaa_od5_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaa_od5_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaa_od5_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaa_od5_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaa_od5_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaa_od5_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaa_od5_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaa_od5_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaa_od5_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaa_od5_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaa_od5_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaa_od5_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaa_od5_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaa_od5_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaa_od5_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaa_od5_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaa_od5_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaa_od5_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaa_od5_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaa_od5_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaa_od5_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaa_od5_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaa_od5_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaa_od5_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaa_od5_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaa_od5_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaa_od5_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaa_od5_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaa_od5_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaa_od5_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaa_od5_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaa_od5_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaa_od5_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaa_od5_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaa_od5_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaa_od5_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaa_od5_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaa_od5_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaa_od5_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaa_od5_59 <|
  hr
private theorem m9t03_04bbaa_od5_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t03_04bbaa_pPos m9t03_04bbaa_pNeg m9t03_04bbaa_pPosCol m9t03_04bbaa_pNegCol
      4134 4135 11104 11106 8000 5
      48 1
      53 4 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t03_04bbaa_pPos m9t03_04bbaa_pNeg m9t03_04bbaa_pPosCol m9t03_04bbaa_pNegCol
      4134 4135 11104 11106 8000 5
      48 1
      884 128 (m9t03_04bbaa_od5_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaa_od5_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaa_od5_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaa_od5_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaa_od5_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaa_od5_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaa_od5_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaa_od5_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaa_od5_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaa_od5_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaa_od5_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaa_od5_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaa_od5_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaa_od5_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaa_od5_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaa_od5_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaa_od5_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaa_od5_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaa_od5_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaa_od5_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaa_od5_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaa_od5_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaa_od5_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaa_od5_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaa_od5_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaa_od5_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaa_od5_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaa_od5_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaa_od5_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaa_od5_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaa_od5_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaa_od5_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaa_od5_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaa_od5_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaa_od5_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaa_od5_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaa_od5_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaa_od5_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaa_od5_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaa_od5_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaa_od5_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaa_od5_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaa_od5_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaa_od5_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaa_od5_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaa_od5_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaa_od5_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaa_od5_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaa_od5_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaa_od5_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaa_od5_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaa_od5_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaa_od5_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaa_od5_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaa_od5_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaa_od5_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaa_od5_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaa_od5_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaa_od5_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaa_od5_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaa_od5_119 <|
  hr
private theorem m9t03_04bbaa_od5_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t03_04bbaa_pPos m9t03_04bbaa_pNeg m9t03_04bbaa_pPosCol m9t03_04bbaa_pNegCol
      4134 4135 11104 11106 8000 5
      48 1
      53 4 m9t03_04bbaa_od5_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaa_od5_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaa_od5_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaa_od5_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaa_od5_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaa_od5_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaa_od5_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaa_od5_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaa_od5_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaa_od5_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaa_od5_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaa_od5_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaa_od5_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaa_od5_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaa_od5_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaa_od5_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaa_od5_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaa_od5_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaa_od5_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaa_od5_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaa_od5_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaa_od5_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaa_od5_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaa_od5_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaa_od5_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaa_od5_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaa_od5_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaa_od5_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaa_od5_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaa_od5_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaa_od5_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaa_od5_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaa_od5_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaa_od5_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaa_od5_153 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m9t03_04bbaa_od5_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t03_04bbaa_pPos m9t03_04bbaa_pNeg m9t03_04bbaa_pPosCol m9t03_04bbaa_pNegCol
      4134 4135 11104 11106 8000 5
      48 1
      6 1 m9t03_04bbaa_od5_boxes = true :=
  m9t03_04bbaa_od5_ok_s0 <|
  m9t03_04bbaa_od5_ok_s1 <|
  m9t03_04bbaa_od5_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
