/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6S107aCore

/-!
# Mixed Odd Chunk 5 for `[0.5177,0.51805]x[1.3935,1.394]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [5..5]` for `b6s1_07a` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b6s1_07a_od5_0 :
    b6s1_07a_odBoxOk 5
      ⟨96, 97, 16, 42, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b6s1_07a_od5_1 :
    b6s1_07a_odBoxOk 5
      ⟨97, 98, 16, 42, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b6s1_07a_od5_2 :
    b6s1_07a_odBoxOk 5
      ⟨98, 99, 16, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6s1_07a_od5_3 :
    b6s1_07a_odBoxOk 5
      ⟨198, 199, 32, 42, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b6s1_07a_od5_4 :
    b6s1_07a_odBoxOk 5
      ⟨199, 200, 32, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b6s1_07a_od5_5 :
    b6s1_07a_odBoxOk 5
      ⟨200, 201, 32, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6s1_07a_od5_6 :
    b6s1_07a_odBoxOk 5
      ⟨201, 202, 32, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6s1_07a_od5_7 :
    b6s1_07a_odBoxOk 5
      ⟨202, 203, 32, 42, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b6s1_07a_od5_8 :
    b6s1_07a_odBoxOk 5
      ⟨406, 407, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6s1_07a_od5_9 :
    b6s1_07a_odBoxOk 5
      ⟨407, 408, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6s1_07a_od5_10 :
    b6s1_07a_odBoxOk 5
      ⟨408, 409, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6s1_07a_od5_11 :
    b6s1_07a_odBoxOk 5
      ⟨409, 410, 64, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6s1_07a_od5_12 :
    b6s1_07a_odBoxOk 5
      ⟨410, 411, 64, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6s1_07a_od5_13 :
    b6s1_07a_odBoxOk 5
      ⟨411, 412, 64, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6s1_07a_od5_14 :
    b6s1_07a_odBoxOk 5
      ⟨412, 413, 64, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6s1_07a_od5_15 :
    b6s1_07a_odBoxOk 5
      ⟨413, 414, 64, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6s1_07a_od5_16 :
    b6s1_07a_odBoxOk 5
      ⟨414, 415, 64, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6s1_07a_od5_17 :
    b6s1_07a_odBoxOk 5
      ⟨415, 416, 64, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6s1_07a_od5_18 :
    b6s1_07a_odBoxOk 5
      ⟨832, 833, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07a_od5_19 :
    b6s1_07a_odBoxOk 5
      ⟨833, 835, 128, 42, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07a_od5_20 :
    b6s1_07a_odBoxOk 5
      ⟨835, 837, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07a_od5_21 :
    b6s1_07a_odBoxOk 5
      ⟨837, 839, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07a_od5_22 :
    b6s1_07a_odBoxOk 5
      ⟨839, 841, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07a_od5_23 :
    b6s1_07a_odBoxOk 5
      ⟨841, 843, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07a_od5_24 :
    b6s1_07a_odBoxOk 5
      ⟨843, 845, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07a_od5_25 :
    b6s1_07a_odBoxOk 5
      ⟨845, 847, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07a_od5_26 :
    b6s1_07a_odBoxOk 5
      ⟨847, 849, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07a_od5_27 :
    b6s1_07a_odBoxOk 5
      ⟨849, 851, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07a_od5_28 :
    b6s1_07a_odBoxOk 5
      ⟨851, 853, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07a_od5_29 :
    b6s1_07a_odBoxOk 5
      ⟨853, 855, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07a_od5_30 :
    b6s1_07a_odBoxOk 5
      ⟨855, 857, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07a_od5_31 :
    b6s1_07a_odBoxOk 5
      ⟨857, 859, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07a_od5_32 :
    b6s1_07a_odBoxOk 5
      ⟨859, 861, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07a_od5_33 :
    b6s1_07a_odBoxOk 5
      ⟨861, 863, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07a_od5_34 :
    b6s1_07a_odBoxOk 5
      ⟨863, 865, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07a_od5_35 :
    b6s1_07a_odBoxOk 5
      ⟨865, 867, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07a_od5_36 :
    b6s1_07a_odBoxOk 5
      ⟨867, 869, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07a_od5_37 :
    b6s1_07a_odBoxOk 5
      ⟨869, 871, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07a_od5_38 :
    b6s1_07a_odBoxOk 5
      ⟨871, 873, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07a_od5_39 :
    b6s1_07a_odBoxOk 5
      ⟨873, 875, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07a_od5_40 :
    b6s1_07a_odBoxOk 5
      ⟨875, 877, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07a_od5_41 :
    b6s1_07a_odBoxOk 5
      ⟨877, 879, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07a_od5_42 :
    b6s1_07a_odBoxOk 5
      ⟨879, 881, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07a_od5_43 :
    b6s1_07a_odBoxOk 5
      ⟨881, 883, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07a_od5_44 :
    b6s1_07a_odBoxOk 5
      ⟨883, 885, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07a_od5_45 :
    b6s1_07a_odBoxOk 5
      ⟨885, 887, 128, 42, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07a_od5_46 :
    b6s1_07a_odBoxOk 5
      ⟨887, 888, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07a_od5_47 :
    b6s1_07a_odBoxOk 5
      ⟨888, 889, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07a_od5_48 :
    b6s1_07a_odBoxOk 5
      ⟨889, 890, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07a_od5_49 :
    b6s1_07a_odBoxOk 5
      ⟨445, 446, 64, 42, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07a_od5_50 :
    b6s1_07a_odBoxOk 5
      ⟨446, 447, 64, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07a_od5_51 :
    b6s1_07a_odBoxOk 5
      ⟨447, 448, 64, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07a_od5_52 :
    b6s1_07a_odBoxOk 5
      ⟨448, 449, 64, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07a_od5_53 :
    b6s1_07a_odBoxOk 5
      ⟨449, 450, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07a_od5_54 :
    b6s1_07a_odBoxOk 5
      ⟨450, 451, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07a_od5_55 :
    b6s1_07a_odBoxOk 5
      ⟨451, 452, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07a_od5_56 :
    b6s1_07a_odBoxOk 5
      ⟨452, 453, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07a_od5_57 :
    b6s1_07a_odBoxOk 5
      ⟨453, 454, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07a_od5_58 :
    b6s1_07a_odBoxOk 5
      ⟨454, 455, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07a_od5_59 :
    b6s1_07a_odBoxOk 5
      ⟨455, 456, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07a_od5_60 :
    b6s1_07a_odBoxOk 5
      ⟨228, 229, 32, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07a_od5_61 :
    b6s1_07a_odBoxOk 5
      ⟨229, 230, 32, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07a_od5_62 :
    b6s1_07a_odBoxOk 5
      ⟨230, 231, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07a_od5_63 :
    b6s1_07a_odBoxOk 5
      ⟨231, 232, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07a_od5_64 :
    b6s1_07a_odBoxOk 5
      ⟨232, 233, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07a_od5_65 :
    b6s1_07a_odBoxOk 5
      ⟨233, 234, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07a_od5_66 :
    b6s1_07a_odBoxOk 5
      ⟨234, 235, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07a_od5_67 :
    b6s1_07a_odBoxOk 5
      ⟨235, 236, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07a_od5_68 :
    b6s1_07a_odBoxOk 5
      ⟨118, 119, 16, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07a_od5_69 :
    b6s1_07a_odBoxOk 5
      ⟨119, 120, 16, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07a_od5_70 :
    b6s1_07a_odBoxOk 5
      ⟨120, 121, 16, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07a_od5_71 :
    b6s1_07a_odBoxOk 5
      ⟨121, 122, 16, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07a_od5_72 :
    b6s1_07a_odBoxOk 5
      ⟨122, 123, 16, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07a_od5_73 :
    b6s1_07a_odBoxOk 5
      ⟨123, 124, 16, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07a_od5_74 :
    b6s1_07a_odBoxOk 5
      ⟨124, 125, 16, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07a_od5_75 :
    b6s1_07a_odBoxOk 5
      ⟨125, 126, 16, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07a_od5_76 :
    b6s1_07a_odBoxOk 5
      ⟨63, 64, 8, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07a_od5_77 :
    b6s1_07a_odBoxOk 5
      ⟨64, 65, 8, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07a_od5_78 :
    b6s1_07a_odBoxOk 5
      ⟨65, 66, 8, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07a_od5_79 :
    b6s1_07a_odBoxOk 5
      ⟨66, 67, 8, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07a_od5_80 :
    b6s1_07a_odBoxOk 5
      ⟨67, 68, 8, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07a_od5_81 :
    b6s1_07a_odBoxOk 5
      ⟨68, 69, 8, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07a_od5_82 :
    b6s1_07a_odBoxOk 5
      ⟨69, 70, 8, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07a_od5_83 :
    b6s1_07a_odBoxOk 5
      ⟨70, 71, 8, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07a_od5_84 :
    b6s1_07a_odBoxOk 5
      ⟨71, 72, 8, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07a_od5_85 :
    b6s1_07a_odBoxOk 5
      ⟨36, 37, 4, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07a_od5_86 :
    b6s1_07a_odBoxOk 5
      ⟨37, 38, 4, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07a_od5_87 :
    b6s1_07a_odBoxOk 5
      ⟨38, 39, 4, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07a_od5_88 :
    b6s1_07a_odBoxOk 5
      ⟨39, 40, 4, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07a_od5_89 :
    b6s1_07a_odBoxOk 5
      ⟨40, 41, 4, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07a_od5_90 :
    b6s1_07a_odBoxOk 5
      ⟨41, 42, 4, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07a_od5_91 :
    b6s1_07a_odBoxOk 5
      ⟨42, 43, 4, 38, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_07a_od5_92 :
    b6s1_07a_odBoxOk 5
      ⟨43, 44, 4, 38, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_07a_od5_93 :
    b6s1_07a_odBoxOk 5
      ⟨44, 45, 4, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_07a_od5_94 :
    b6s1_07a_odBoxOk 5
      ⟨45, 46, 4, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_07a_od5_95 :
    b6s1_07a_odBoxOk 5
      ⟨46, 47, 4, 37, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_07a_od5_96 :
    b6s1_07a_odBoxOk 5
      ⟨47, 48, 4, 37, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_07a_od5_97 :
    b6s1_07a_odBoxOk 5
      ⟨48, 49, 4, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_07a_od5_98 :
    b6s1_07a_odBoxOk 5
      ⟨49, 51, 4, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07a_od5_99 :
    b6s1_07a_odBoxOk 5
      ⟨51, 53, 4, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07a_od5_100 :
    b6s1_07a_odBoxOk 5
      ⟨53, 55, 4, 35, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_07a_od5_101 :
    b6s1_07a_odBoxOk 5
      ⟨55, 57, 4, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_07a_od5_102 :
    b6s1_07a_odBoxOk 5
      ⟨57, 59, 4, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_07a_od5_103 :
    b6s1_07a_odBoxOk 5
      ⟨59, 61, 4, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_07a_od5_104 :
    b6s1_07a_odBoxOk 5
      ⟨61, 63, 4, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_07a_od5_105 :
    b6s1_07a_odBoxOk 5
      ⟨63, 65, 4, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_07a_od5_106 :
    b6s1_07a_odBoxOk 5
      ⟨65, 67, 4, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_07a_od5_107 :
    b6s1_07a_odBoxOk 5
      ⟨67, 69, 4, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_07a_od5_108 :
    b6s1_07a_odBoxOk 5
      ⟨69, 71, 4, 31, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_07a_od5_109 :
    b6s1_07a_odBoxOk 5
      ⟨71, 73, 4, 31, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_07a_od5_110 :
    b6s1_07a_odBoxOk 5
      ⟨73, 75, 4, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_07a_od5_111 :
    b6s1_07a_odBoxOk 5
      ⟨75, 77, 4, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_07a_od5_112 :
    b6s1_07a_odBoxOk 5
      ⟨77, 81, 4, 29, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_07a_od5_113 :
    b6s1_07a_odBoxOk 5
      ⟨81, 85, 4, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_07a_od5_114 :
    b6s1_07a_odBoxOk 5
      ⟨85, 89, 4, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_07a_od5_115 :
    b6s1_07a_odBoxOk 5
      ⟨89, 93, 4, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_07a_od5_116 :
    b6s1_07a_odBoxOk 5
      ⟨93, 97, 4, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_07a_od5_117 :
    b6s1_07a_odBoxOk 5
      ⟨97, 101, 4, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_07a_od5_118 :
    b6s1_07a_odBoxOk 5
      ⟨101, 105, 4, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_07a_od5_119 :
    b6s1_07a_odBoxOk 5
      ⟨105, 109, 4, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_07a_od5_120 :
    b6s1_07a_odBoxOk 5
      ⟨109, 113, 4, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_07a_od5_121 :
    b6s1_07a_odBoxOk 5
      ⟨113, 117, 4, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_07a_od5_122 :
    b6s1_07a_odBoxOk 5
      ⟨117, 125, 4, 19, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_07a_od5_123 :
    b6s1_07a_odBoxOk 5
      ⟨125, 133, 4, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_07a_od5_124 :
    b6s1_07a_odBoxOk 5
      ⟨133, 141, 4, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_07a_od5_125 :
    b6s1_07a_odBoxOk 5
      ⟨141, 149, 4, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_07a_od5_126 :
    b6s1_07a_odBoxOk 5
      ⟨149, 157, 4, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_07a_od5_127 :
    b6s1_07a_odBoxOk 5
      ⟨157, 165, 4, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_07a_od5_128 :
    b6s1_07a_odBoxOk 5
      ⟨165, 173, 4, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_07a_od5_129 :
    b6s1_07a_odBoxOk 5
      ⟨173, 181, 4, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_07a_od5_130 :
    b6s1_07a_odBoxOk 5
      ⟨181, 192, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_07a_od5_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6s1_07a_pPos b6s1_07a_pNeg b6s1_07a_pPosCol b6s1_07a_pNegCol
      10354 10361 27870 27880 20000 5
      48 1
      456 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6s1_07a_pPos b6s1_07a_pNeg b6s1_07a_pPosCol b6s1_07a_pNegCol
      10354 10361 27870 27880 20000 5
      48 1
      6 1 (b6s1_07a_od5_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07a_od5_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07a_od5_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07a_od5_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07a_od5_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07a_od5_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07a_od5_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07a_od5_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07a_od5_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07a_od5_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07a_od5_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07a_od5_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07a_od5_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07a_od5_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07a_od5_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07a_od5_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07a_od5_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07a_od5_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07a_od5_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07a_od5_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07a_od5_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07a_od5_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07a_od5_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07a_od5_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07a_od5_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07a_od5_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07a_od5_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07a_od5_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07a_od5_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07a_od5_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07a_od5_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07a_od5_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07a_od5_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07a_od5_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07a_od5_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07a_od5_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07a_od5_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07a_od5_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07a_od5_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07a_od5_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07a_od5_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07a_od5_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07a_od5_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07a_od5_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07a_od5_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07a_od5_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07a_od5_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07a_od5_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07a_od5_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07a_od5_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07a_od5_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07a_od5_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07a_od5_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07a_od5_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07a_od5_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07a_od5_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07a_od5_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07a_od5_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07a_od5_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07a_od5_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07a_od5_59 <|
  hr
private theorem b6s1_07a_od5_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6s1_07a_pPos b6s1_07a_pNeg b6s1_07a_pPosCol b6s1_07a_pNegCol
      10354 10361 27870 27880 20000 5
      48 1
      109 4 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6s1_07a_pPos b6s1_07a_pNeg b6s1_07a_pPosCol b6s1_07a_pNegCol
      10354 10361 27870 27880 20000 5
      48 1
      456 64 (b6s1_07a_od5_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07a_od5_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07a_od5_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07a_od5_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07a_od5_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07a_od5_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07a_od5_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07a_od5_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07a_od5_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07a_od5_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07a_od5_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07a_od5_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07a_od5_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07a_od5_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07a_od5_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07a_od5_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07a_od5_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07a_od5_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07a_od5_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07a_od5_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07a_od5_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07a_od5_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07a_od5_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07a_od5_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07a_od5_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07a_od5_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07a_od5_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07a_od5_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07a_od5_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07a_od5_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07a_od5_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07a_od5_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07a_od5_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07a_od5_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07a_od5_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07a_od5_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07a_od5_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07a_od5_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07a_od5_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07a_od5_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07a_od5_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07a_od5_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07a_od5_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07a_od5_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07a_od5_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07a_od5_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07a_od5_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07a_od5_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07a_od5_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07a_od5_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07a_od5_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07a_od5_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07a_od5_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07a_od5_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07a_od5_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07a_od5_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07a_od5_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07a_od5_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07a_od5_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07a_od5_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07a_od5_119 <|
  hr
private theorem b6s1_07a_od5_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6s1_07a_pPos b6s1_07a_pNeg b6s1_07a_pPosCol b6s1_07a_pNegCol
      10354 10361 27870 27880 20000 5
      48 1
      109 4 b6s1_07a_od5_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07a_od5_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07a_od5_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07a_od5_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07a_od5_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07a_od5_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07a_od5_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07a_od5_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07a_od5_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07a_od5_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07a_od5_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07a_od5_130 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem b6s1_07a_od5_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6s1_07a_pPos b6s1_07a_pNeg b6s1_07a_pPosCol b6s1_07a_pNegCol
      10354 10361 27870 27880 20000 5
      48 1
      6 1 b6s1_07a_od5_boxes = true :=
  b6s1_07a_od5_ok_s0 <|
  b6s1_07a_od5_ok_s1 <|
  b6s1_07a_od5_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
