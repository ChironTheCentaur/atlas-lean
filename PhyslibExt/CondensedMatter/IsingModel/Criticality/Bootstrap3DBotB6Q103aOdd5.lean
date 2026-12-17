/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6Q103aCore

/-!
# Mixed Odd Chunk 5 for `[0.5177,0.51805]x[1.396,1.3965]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [5..5]` for `b6q1_03a` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b6q1_03a_od5_0 :
    b6q1_03a_odBoxOk 5
      ⟨96, 97, 16, 42, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b6q1_03a_od5_1 :
    b6q1_03a_odBoxOk 5
      ⟨97, 98, 16, 42, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b6q1_03a_od5_2 :
    b6q1_03a_odBoxOk 5
      ⟨98, 99, 16, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b6q1_03a_od5_3 :
    b6q1_03a_odBoxOk 5
      ⟨99, 100, 16, 42, 14, 4, true⟩ = true := by
  decide +kernel
private theorem b6q1_03a_od5_4 :
    b6q1_03a_odBoxOk 5
      ⟨200, 201, 32, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b6q1_03a_od5_5 :
    b6q1_03a_odBoxOk 5
      ⟨201, 202, 32, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6q1_03a_od5_6 :
    b6q1_03a_odBoxOk 5
      ⟨202, 203, 32, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6q1_03a_od5_7 :
    b6q1_03a_odBoxOk 5
      ⟨203, 204, 32, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6q1_03a_od5_8 :
    b6q1_03a_odBoxOk 5
      ⟨204, 205, 32, 42, 15, 1, true⟩ = true := by
  decide +kernel
private theorem b6q1_03a_od5_9 :
    b6q1_03a_odBoxOk 5
      ⟨410, 411, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6q1_03a_od5_10 :
    b6q1_03a_odBoxOk 5
      ⟨411, 412, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6q1_03a_od5_11 :
    b6q1_03a_odBoxOk 5
      ⟨412, 413, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6q1_03a_od5_12 :
    b6q1_03a_odBoxOk 5
      ⟨413, 414, 64, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6q1_03a_od5_13 :
    b6q1_03a_odBoxOk 5
      ⟨414, 415, 64, 42, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b6q1_03a_od5_14 :
    b6q1_03a_odBoxOk 5
      ⟨415, 416, 64, 42, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b6q1_03a_od5_15 :
    b6q1_03a_odBoxOk 5
      ⟨832, 833, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03a_od5_16 :
    b6q1_03a_odBoxOk 5
      ⟨833, 834, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03a_od5_17 :
    b6q1_03a_odBoxOk 5
      ⟨834, 835, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03a_od5_18 :
    b6q1_03a_odBoxOk 5
      ⟨835, 836, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03a_od5_19 :
    b6q1_03a_odBoxOk 5
      ⟨836, 837, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03a_od5_20 :
    b6q1_03a_odBoxOk 5
      ⟨837, 838, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03a_od5_21 :
    b6q1_03a_odBoxOk 5
      ⟨838, 839, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03a_od5_22 :
    b6q1_03a_odBoxOk 5
      ⟨839, 840, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03a_od5_23 :
    b6q1_03a_odBoxOk 5
      ⟨840, 841, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03a_od5_24 :
    b6q1_03a_odBoxOk 5
      ⟨841, 842, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03a_od5_25 :
    b6q1_03a_odBoxOk 5
      ⟨842, 843, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03a_od5_26 :
    b6q1_03a_odBoxOk 5
      ⟨843, 844, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03a_od5_27 :
    b6q1_03a_odBoxOk 5
      ⟨844, 845, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03a_od5_28 :
    b6q1_03a_odBoxOk 5
      ⟨845, 846, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03a_od5_29 :
    b6q1_03a_odBoxOk 5
      ⟨846, 847, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03a_od5_30 :
    b6q1_03a_odBoxOk 5
      ⟨847, 848, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03a_od5_31 :
    b6q1_03a_odBoxOk 5
      ⟨848, 849, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03a_od5_32 :
    b6q1_03a_odBoxOk 5
      ⟨849, 850, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03a_od5_33 :
    b6q1_03a_odBoxOk 5
      ⟨850, 851, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03a_od5_34 :
    b6q1_03a_odBoxOk 5
      ⟨851, 853, 128, 42, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03a_od5_35 :
    b6q1_03a_odBoxOk 5
      ⟨853, 855, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03a_od5_36 :
    b6q1_03a_odBoxOk 5
      ⟨855, 857, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03a_od5_37 :
    b6q1_03a_odBoxOk 5
      ⟨857, 859, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03a_od5_38 :
    b6q1_03a_odBoxOk 5
      ⟨859, 861, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03a_od5_39 :
    b6q1_03a_odBoxOk 5
      ⟨861, 863, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03a_od5_40 :
    b6q1_03a_odBoxOk 5
      ⟨863, 865, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03a_od5_41 :
    b6q1_03a_odBoxOk 5
      ⟨865, 867, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03a_od5_42 :
    b6q1_03a_odBoxOk 5
      ⟨867, 869, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03a_od5_43 :
    b6q1_03a_odBoxOk 5
      ⟨869, 871, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03a_od5_44 :
    b6q1_03a_odBoxOk 5
      ⟨871, 873, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03a_od5_45 :
    b6q1_03a_odBoxOk 5
      ⟨873, 875, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03a_od5_46 :
    b6q1_03a_odBoxOk 5
      ⟨875, 877, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03a_od5_47 :
    b6q1_03a_odBoxOk 5
      ⟨877, 879, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03a_od5_48 :
    b6q1_03a_odBoxOk 5
      ⟨879, 881, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03a_od5_49 :
    b6q1_03a_odBoxOk 5
      ⟨881, 883, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03a_od5_50 :
    b6q1_03a_odBoxOk 5
      ⟨883, 885, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03a_od5_51 :
    b6q1_03a_odBoxOk 5
      ⟨885, 887, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03a_od5_52 :
    b6q1_03a_odBoxOk 5
      ⟨887, 889, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03a_od5_53 :
    b6q1_03a_odBoxOk 5
      ⟨889, 891, 128, 42, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03a_od5_54 :
    b6q1_03a_odBoxOk 5
      ⟨891, 892, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03a_od5_55 :
    b6q1_03a_odBoxOk 5
      ⟨892, 893, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03a_od5_56 :
    b6q1_03a_odBoxOk 5
      ⟨893, 894, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03a_od5_57 :
    b6q1_03a_odBoxOk 5
      ⟨894, 895, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03a_od5_58 :
    b6q1_03a_odBoxOk 5
      ⟨895, 896, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03a_od5_59 :
    b6q1_03a_odBoxOk 5
      ⟨896, 897, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03a_od5_60 :
    b6q1_03a_odBoxOk 5
      ⟨897, 898, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03a_od5_61 :
    b6q1_03a_odBoxOk 5
      ⟨898, 899, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03a_od5_62 :
    b6q1_03a_odBoxOk 5
      ⟨899, 900, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03a_od5_63 :
    b6q1_03a_odBoxOk 5
      ⟨450, 451, 64, 41, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03a_od5_64 :
    b6q1_03a_odBoxOk 5
      ⟨451, 452, 64, 41, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03a_od5_65 :
    b6q1_03a_odBoxOk 5
      ⟨452, 453, 64, 41, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03a_od5_66 :
    b6q1_03a_odBoxOk 5
      ⟨453, 454, 64, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03a_od5_67 :
    b6q1_03a_odBoxOk 5
      ⟨454, 455, 64, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03a_od5_68 :
    b6q1_03a_odBoxOk 5
      ⟨455, 456, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03a_od5_69 :
    b6q1_03a_odBoxOk 5
      ⟨456, 457, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03a_od5_70 :
    b6q1_03a_odBoxOk 5
      ⟨457, 458, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03a_od5_71 :
    b6q1_03a_odBoxOk 5
      ⟨458, 459, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03a_od5_72 :
    b6q1_03a_odBoxOk 5
      ⟨459, 460, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03a_od5_73 :
    b6q1_03a_odBoxOk 5
      ⟨460, 461, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03a_od5_74 :
    b6q1_03a_odBoxOk 5
      ⟨461, 462, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03a_od5_75 :
    b6q1_03a_odBoxOk 5
      ⟨231, 232, 32, 41, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03a_od5_76 :
    b6q1_03a_odBoxOk 5
      ⟨232, 233, 32, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03a_od5_77 :
    b6q1_03a_odBoxOk 5
      ⟨233, 234, 32, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03a_od5_78 :
    b6q1_03a_odBoxOk 5
      ⟨234, 235, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03a_od5_79 :
    b6q1_03a_odBoxOk 5
      ⟨235, 236, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03a_od5_80 :
    b6q1_03a_odBoxOk 5
      ⟨236, 237, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03a_od5_81 :
    b6q1_03a_odBoxOk 5
      ⟨237, 238, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03a_od5_82 :
    b6q1_03a_odBoxOk 5
      ⟨238, 239, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03a_od5_83 :
    b6q1_03a_odBoxOk 5
      ⟨239, 240, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03a_od5_84 :
    b6q1_03a_odBoxOk 5
      ⟨240, 241, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03a_od5_85 :
    b6q1_03a_odBoxOk 5
      ⟨241, 243, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03a_od5_86 :
    b6q1_03a_odBoxOk 5
      ⟨243, 245, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03a_od5_87 :
    b6q1_03a_odBoxOk 5
      ⟨245, 247, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03a_od5_88 :
    b6q1_03a_odBoxOk 5
      ⟨247, 249, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03a_od5_89 :
    b6q1_03a_odBoxOk 5
      ⟨249, 251, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03a_od5_90 :
    b6q1_03a_odBoxOk 5
      ⟨251, 253, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03a_od5_91 :
    b6q1_03a_odBoxOk 5
      ⟨253, 255, 32, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03a_od5_92 :
    b6q1_03a_odBoxOk 5
      ⟨255, 257, 32, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03a_od5_93 :
    b6q1_03a_odBoxOk 5
      ⟨257, 259, 32, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03a_od5_94 :
    b6q1_03a_odBoxOk 5
      ⟨259, 263, 32, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03a_od5_95 :
    b6q1_03a_odBoxOk 5
      ⟨263, 267, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03a_od5_96 :
    b6q1_03a_odBoxOk 5
      ⟨267, 271, 32, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03a_od5_97 :
    b6q1_03a_odBoxOk 5
      ⟨271, 275, 32, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03a_od5_98 :
    b6q1_03a_odBoxOk 5
      ⟨275, 279, 32, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03a_od5_99 :
    b6q1_03a_odBoxOk 5
      ⟨279, 283, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03a_od5_100 :
    b6q1_03a_odBoxOk 5
      ⟨283, 287, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03a_od5_101 :
    b6q1_03a_odBoxOk 5
      ⟨287, 291, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03a_od5_102 :
    b6q1_03a_odBoxOk 5
      ⟨291, 295, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03a_od5_103 :
    b6q1_03a_odBoxOk 5
      ⟨295, 299, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03a_od5_104 :
    b6q1_03a_odBoxOk 5
      ⟨299, 303, 32, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03a_od5_105 :
    b6q1_03a_odBoxOk 5
      ⟨303, 311, 32, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03a_od5_106 :
    b6q1_03a_odBoxOk 5
      ⟨311, 319, 32, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03a_od5_107 :
    b6q1_03a_odBoxOk 5
      ⟨319, 327, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03a_od5_108 :
    b6q1_03a_odBoxOk 5
      ⟨327, 335, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03a_od5_109 :
    b6q1_03a_odBoxOk 5
      ⟨335, 343, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03a_od5_110 :
    b6q1_03a_odBoxOk 5
      ⟨343, 351, 32, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03a_od5_111 :
    b6q1_03a_odBoxOk 5
      ⟨351, 359, 32, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03a_od5_112 :
    b6q1_03a_odBoxOk 5
      ⟨359, 367, 32, 37, 9, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03a_od5_113 :
    b6q1_03a_odBoxOk 5
      ⟨367, 375, 32, 37, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03a_od5_114 :
    b6q1_03a_odBoxOk 5
      ⟨375, 383, 32, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03a_od5_115 :
    b6q1_03a_odBoxOk 5
      ⟨383, 391, 32, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03a_od5_116 :
    b6q1_03a_odBoxOk 5
      ⟨391, 399, 32, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03a_od5_117 :
    b6q1_03a_odBoxOk 5
      ⟨399, 407, 32, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03a_od5_118 :
    b6q1_03a_odBoxOk 5
      ⟨407, 415, 32, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03a_od5_119 :
    b6q1_03a_odBoxOk 5
      ⟨415, 423, 32, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03a_od5_120 :
    b6q1_03a_odBoxOk 5
      ⟨423, 439, 32, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03a_od5_121 :
    b6q1_03a_odBoxOk 5
      ⟨439, 455, 32, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03a_od5_122 :
    b6q1_03a_odBoxOk 5
      ⟨455, 471, 32, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03a_od5_123 :
    b6q1_03a_odBoxOk 5
      ⟨471, 487, 32, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03a_od5_124 :
    b6q1_03a_odBoxOk 5
      ⟨487, 503, 32, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03a_od5_125 :
    b6q1_03a_odBoxOk 5
      ⟨503, 519, 32, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03a_od5_126 :
    b6q1_03a_odBoxOk 5
      ⟨519, 535, 32, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03a_od5_127 :
    b6q1_03a_odBoxOk 5
      ⟨535, 551, 32, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03a_od5_128 :
    b6q1_03a_odBoxOk 5
      ⟨551, 567, 32, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03a_od5_129 :
    b6q1_03a_odBoxOk 5
      ⟨567, 583, 32, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03a_od5_130 :
    b6q1_03a_odBoxOk 5
      ⟨583, 599, 32, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03a_od5_131 :
    b6q1_03a_odBoxOk 5
      ⟨599, 615, 32, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03a_od5_132 :
    b6q1_03a_odBoxOk 5
      ⟨615, 631, 32, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03a_od5_133 :
    b6q1_03a_odBoxOk 5
      ⟨631, 647, 32, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03a_od5_134 :
    b6q1_03a_odBoxOk 5
      ⟨647, 663, 32, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03a_od5_135 :
    b6q1_03a_odBoxOk 5
      ⟨663, 679, 32, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03a_od5_136 :
    b6q1_03a_odBoxOk 5
      ⟨679, 695, 32, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03a_od5_137 :
    b6q1_03a_odBoxOk 5
      ⟨695, 727, 32, 27, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03a_od5_138 :
    b6q1_03a_odBoxOk 5
      ⟨727, 759, 32, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03a_od5_139 :
    b6q1_03a_odBoxOk 5
      ⟨759, 791, 32, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03a_od5_140 :
    b6q1_03a_odBoxOk 5
      ⟨791, 823, 32, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03a_od5_141 :
    b6q1_03a_odBoxOk 5
      ⟨823, 855, 32, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03a_od5_142 :
    b6q1_03a_odBoxOk 5
      ⟨855, 887, 32, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03a_od5_143 :
    b6q1_03a_odBoxOk 5
      ⟨887, 919, 32, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03a_od5_144 :
    b6q1_03a_odBoxOk 5
      ⟨919, 951, 32, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03a_od5_145 :
    b6q1_03a_odBoxOk 5
      ⟨951, 983, 32, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03a_od5_146 :
    b6q1_03a_odBoxOk 5
      ⟨983, 1015, 32, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03a_od5_147 :
    b6q1_03a_odBoxOk 5
      ⟨1015, 1047, 32, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03a_od5_148 :
    b6q1_03a_odBoxOk 5
      ⟨1047, 1079, 32, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03a_od5_149 :
    b6q1_03a_odBoxOk 5
      ⟨1079, 1111, 32, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03a_od5_150 :
    b6q1_03a_odBoxOk 5
      ⟨1111, 1143, 32, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03a_od5_151 :
    b6q1_03a_odBoxOk 5
      ⟨1143, 1175, 32, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03a_od5_152 :
    b6q1_03a_odBoxOk 5
      ⟨1175, 1207, 32, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03a_od5_153 :
    b6q1_03a_odBoxOk 5
      ⟨1207, 1271, 32, 11, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03a_od5_154 :
    b6q1_03a_odBoxOk 5
      ⟨1271, 1335, 32, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03a_od5_155 :
    b6q1_03a_odBoxOk 5
      ⟨1335, 1399, 32, 7, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03a_od5_156 :
    b6q1_03a_odBoxOk 5
      ⟨1399, 1463, 32, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03a_od5_157 :
    b6q1_03a_odBoxOk 5
      ⟨1463, 1536, 32, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03a_od5_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6q1_03a_pPos b6q1_03a_pNeg b6q1_03a_pPosCol b6q1_03a_pNegCol
      10354 10361 27920 27930 20000 5
      48 1
      897 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6q1_03a_pPos b6q1_03a_pNeg b6q1_03a_pPosCol b6q1_03a_pNegCol
      10354 10361 27920 27930 20000 5
      48 1
      6 1 (b6q1_03a_od5_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03a_od5_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03a_od5_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03a_od5_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03a_od5_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03a_od5_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03a_od5_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03a_od5_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03a_od5_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03a_od5_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03a_od5_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03a_od5_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03a_od5_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03a_od5_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03a_od5_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03a_od5_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03a_od5_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03a_od5_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03a_od5_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03a_od5_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03a_od5_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03a_od5_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03a_od5_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03a_od5_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03a_od5_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03a_od5_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03a_od5_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03a_od5_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03a_od5_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03a_od5_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03a_od5_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03a_od5_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03a_od5_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03a_od5_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03a_od5_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03a_od5_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03a_od5_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03a_od5_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03a_od5_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03a_od5_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03a_od5_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03a_od5_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03a_od5_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03a_od5_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03a_od5_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03a_od5_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03a_od5_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03a_od5_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03a_od5_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03a_od5_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03a_od5_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03a_od5_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03a_od5_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03a_od5_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03a_od5_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03a_od5_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03a_od5_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03a_od5_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03a_od5_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03a_od5_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03a_od5_59 <|
  hr
private theorem b6q1_03a_od5_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6q1_03a_pPos b6q1_03a_pNeg b6q1_03a_pPosCol b6q1_03a_pNegCol
      10354 10361 27920 27930 20000 5
      48 1
      423 32 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6q1_03a_pPos b6q1_03a_pNeg b6q1_03a_pPosCol b6q1_03a_pNegCol
      10354 10361 27920 27930 20000 5
      48 1
      897 128 (b6q1_03a_od5_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03a_od5_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03a_od5_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03a_od5_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03a_od5_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03a_od5_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03a_od5_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03a_od5_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03a_od5_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03a_od5_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03a_od5_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03a_od5_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03a_od5_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03a_od5_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03a_od5_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03a_od5_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03a_od5_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03a_od5_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03a_od5_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03a_od5_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03a_od5_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03a_od5_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03a_od5_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03a_od5_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03a_od5_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03a_od5_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03a_od5_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03a_od5_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03a_od5_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03a_od5_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03a_od5_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03a_od5_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03a_od5_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03a_od5_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03a_od5_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03a_od5_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03a_od5_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03a_od5_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03a_od5_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03a_od5_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03a_od5_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03a_od5_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03a_od5_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03a_od5_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03a_od5_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03a_od5_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03a_od5_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03a_od5_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03a_od5_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03a_od5_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03a_od5_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03a_od5_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03a_od5_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03a_od5_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03a_od5_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03a_od5_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03a_od5_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03a_od5_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03a_od5_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03a_od5_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03a_od5_119 <|
  hr
private theorem b6q1_03a_od5_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6q1_03a_pPos b6q1_03a_pNeg b6q1_03a_pPosCol b6q1_03a_pNegCol
      10354 10361 27920 27930 20000 5
      48 1
      423 32 b6q1_03a_od5_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03a_od5_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03a_od5_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03a_od5_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03a_od5_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03a_od5_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03a_od5_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03a_od5_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03a_od5_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03a_od5_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03a_od5_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03a_od5_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03a_od5_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03a_od5_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03a_od5_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03a_od5_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03a_od5_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03a_od5_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03a_od5_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03a_od5_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03a_od5_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03a_od5_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03a_od5_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03a_od5_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03a_od5_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03a_od5_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03a_od5_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03a_od5_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03a_od5_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03a_od5_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03a_od5_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03a_od5_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03a_od5_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03a_od5_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03a_od5_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03a_od5_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03a_od5_155 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03a_od5_156 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03a_od5_157 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem b6q1_03a_od5_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6q1_03a_pPos b6q1_03a_pNeg b6q1_03a_pPosCol b6q1_03a_pNegCol
      10354 10361 27920 27930 20000 5
      48 1
      6 1 b6q1_03a_od5_boxes = true :=
  b6q1_03a_od5_ok_s0 <|
  b6q1_03a_od5_ok_s1 <|
  b6q1_03a_od5_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
