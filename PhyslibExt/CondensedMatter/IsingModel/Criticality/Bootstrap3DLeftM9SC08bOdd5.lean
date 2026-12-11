/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9SC08bCore

/-!
# Mixed Odd Chunk 5 for `[0.5165,0.517]x[1.378,1.3785]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [5..5]` for `m9sc_08b` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9sc_08b_od5_0 :
    m9sc_08b_odBoxOk 5
      ⟨96, 97, 16, 42, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od5_1 :
    m9sc_08b_odBoxOk 5
      ⟨97, 98, 16, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od5_2 :
    m9sc_08b_odBoxOk 5
      ⟨196, 197, 32, 42, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od5_3 :
    m9sc_08b_odBoxOk 5
      ⟨197, 198, 32, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od5_4 :
    m9sc_08b_odBoxOk 5
      ⟨198, 199, 32, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od5_5 :
    m9sc_08b_odBoxOk 5
      ⟨199, 200, 32, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od5_6 :
    m9sc_08b_odBoxOk 5
      ⟨200, 201, 32, 42, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od5_7 :
    m9sc_08b_odBoxOk 5
      ⟨402, 403, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od5_8 :
    m9sc_08b_odBoxOk 5
      ⟨403, 404, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od5_9 :
    m9sc_08b_odBoxOk 5
      ⟨404, 405, 64, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od5_10 :
    m9sc_08b_odBoxOk 5
      ⟨405, 406, 64, 42, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od5_11 :
    m9sc_08b_odBoxOk 5
      ⟨812, 813, 128, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od5_12 :
    m9sc_08b_odBoxOk 5
      ⟨813, 814, 128, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od5_13 :
    m9sc_08b_odBoxOk 5
      ⟨814, 815, 128, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od5_14 :
    m9sc_08b_odBoxOk 5
      ⟨815, 816, 128, 42, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od5_15 :
    m9sc_08b_odBoxOk 5
      ⟨816, 817, 128, 42, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od5_16 :
    m9sc_08b_odBoxOk 5
      ⟨817, 818, 128, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od5_17 :
    m9sc_08b_odBoxOk 5
      ⟨818, 819, 128, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od5_18 :
    m9sc_08b_odBoxOk 5
      ⟨819, 820, 128, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od5_19 :
    m9sc_08b_odBoxOk 5
      ⟨820, 821, 128, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od5_20 :
    m9sc_08b_odBoxOk 5
      ⟨821, 823, 128, 42, 16, 1, true⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od5_21 :
    m9sc_08b_odBoxOk 5
      ⟨823, 825, 128, 42, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od5_22 :
    m9sc_08b_odBoxOk 5
      ⟨825, 827, 128, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od5_23 :
    m9sc_08b_odBoxOk 5
      ⟨827, 829, 128, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od5_24 :
    m9sc_08b_odBoxOk 5
      ⟨829, 831, 128, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od5_25 :
    m9sc_08b_odBoxOk 5
      ⟨831, 833, 128, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od5_26 :
    m9sc_08b_odBoxOk 5
      ⟨833, 835, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od5_27 :
    m9sc_08b_odBoxOk 5
      ⟨835, 837, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od5_28 :
    m9sc_08b_odBoxOk 5
      ⟨837, 839, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od5_29 :
    m9sc_08b_odBoxOk 5
      ⟨839, 841, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od5_30 :
    m9sc_08b_odBoxOk 5
      ⟨841, 843, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od5_31 :
    m9sc_08b_odBoxOk 5
      ⟨843, 845, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od5_32 :
    m9sc_08b_odBoxOk 5
      ⟨845, 847, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od5_33 :
    m9sc_08b_odBoxOk 5
      ⟨847, 849, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od5_34 :
    m9sc_08b_odBoxOk 5
      ⟨849, 851, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od5_35 :
    m9sc_08b_odBoxOk 5
      ⟨851, 853, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od5_36 :
    m9sc_08b_odBoxOk 5
      ⟨853, 855, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od5_37 :
    m9sc_08b_odBoxOk 5
      ⟨855, 857, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od5_38 :
    m9sc_08b_odBoxOk 5
      ⟨857, 859, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od5_39 :
    m9sc_08b_odBoxOk 5
      ⟨859, 861, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od5_40 :
    m9sc_08b_odBoxOk 5
      ⟨861, 863, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od5_41 :
    m9sc_08b_odBoxOk 5
      ⟨863, 865, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od5_42 :
    m9sc_08b_odBoxOk 5
      ⟨865, 867, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od5_43 :
    m9sc_08b_odBoxOk 5
      ⟨867, 869, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od5_44 :
    m9sc_08b_odBoxOk 5
      ⟨869, 871, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od5_45 :
    m9sc_08b_odBoxOk 5
      ⟨871, 873, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od5_46 :
    m9sc_08b_odBoxOk 5
      ⟨873, 875, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od5_47 :
    m9sc_08b_odBoxOk 5
      ⟨875, 877, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od5_48 :
    m9sc_08b_odBoxOk 5
      ⟨877, 879, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od5_49 :
    m9sc_08b_odBoxOk 5
      ⟨879, 881, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od5_50 :
    m9sc_08b_odBoxOk 5
      ⟨881, 883, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od5_51 :
    m9sc_08b_odBoxOk 5
      ⟨883, 885, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od5_52 :
    m9sc_08b_odBoxOk 5
      ⟨885, 886, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od5_53 :
    m9sc_08b_odBoxOk 5
      ⟨886, 887, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od5_54 :
    m9sc_08b_odBoxOk 5
      ⟨887, 888, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od5_55 :
    m9sc_08b_odBoxOk 5
      ⟨888, 889, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od5_56 :
    m9sc_08b_odBoxOk 5
      ⟨889, 890, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od5_57 :
    m9sc_08b_odBoxOk 5
      ⟨890, 891, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od5_58 :
    m9sc_08b_odBoxOk 5
      ⟨891, 892, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od5_59 :
    m9sc_08b_odBoxOk 5
      ⟨892, 893, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od5_60 :
    m9sc_08b_odBoxOk 5
      ⟨893, 894, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od5_61 :
    m9sc_08b_odBoxOk 5
      ⟨894, 895, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od5_62 :
    m9sc_08b_odBoxOk 5
      ⟨895, 896, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od5_63 :
    m9sc_08b_odBoxOk 5
      ⟨896, 897, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od5_64 :
    m9sc_08b_odBoxOk 5
      ⟨897, 898, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od5_65 :
    m9sc_08b_odBoxOk 5
      ⟨898, 899, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od5_66 :
    m9sc_08b_odBoxOk 5
      ⟨899, 900, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od5_67 :
    m9sc_08b_odBoxOk 5
      ⟨900, 901, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od5_68 :
    m9sc_08b_odBoxOk 5
      ⟨901, 902, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od5_69 :
    m9sc_08b_odBoxOk 5
      ⟨451, 452, 64, 41, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od5_70 :
    m9sc_08b_odBoxOk 5
      ⟨452, 453, 64, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od5_71 :
    m9sc_08b_odBoxOk 5
      ⟨453, 454, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od5_72 :
    m9sc_08b_odBoxOk 5
      ⟨454, 455, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od5_73 :
    m9sc_08b_odBoxOk 5
      ⟨455, 456, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od5_74 :
    m9sc_08b_odBoxOk 5
      ⟨456, 457, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od5_75 :
    m9sc_08b_odBoxOk 5
      ⟨457, 458, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od5_76 :
    m9sc_08b_odBoxOk 5
      ⟨458, 459, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od5_77 :
    m9sc_08b_odBoxOk 5
      ⟨459, 461, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od5_78 :
    m9sc_08b_odBoxOk 5
      ⟨461, 463, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od5_79 :
    m9sc_08b_odBoxOk 5
      ⟨463, 465, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od5_80 :
    m9sc_08b_odBoxOk 5
      ⟨465, 467, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od5_81 :
    m9sc_08b_odBoxOk 5
      ⟨467, 469, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od5_82 :
    m9sc_08b_odBoxOk 5
      ⟨469, 471, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od5_83 :
    m9sc_08b_odBoxOk 5
      ⟨471, 473, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od5_84 :
    m9sc_08b_odBoxOk 5
      ⟨473, 475, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od5_85 :
    m9sc_08b_odBoxOk 5
      ⟨475, 479, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od5_86 :
    m9sc_08b_odBoxOk 5
      ⟨479, 483, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od5_87 :
    m9sc_08b_odBoxOk 5
      ⟨483, 487, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od5_88 :
    m9sc_08b_odBoxOk 5
      ⟨487, 491, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od5_89 :
    m9sc_08b_odBoxOk 5
      ⟨491, 495, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od5_90 :
    m9sc_08b_odBoxOk 5
      ⟨495, 499, 64, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od5_91 :
    m9sc_08b_odBoxOk 5
      ⟨499, 503, 64, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od5_92 :
    m9sc_08b_odBoxOk 5
      ⟨503, 507, 64, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od5_93 :
    m9sc_08b_odBoxOk 5
      ⟨507, 511, 64, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od5_94 :
    m9sc_08b_odBoxOk 5
      ⟨511, 519, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od5_95 :
    m9sc_08b_odBoxOk 5
      ⟨519, 527, 64, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od5_96 :
    m9sc_08b_odBoxOk 5
      ⟨527, 535, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od5_97 :
    m9sc_08b_odBoxOk 5
      ⟨535, 543, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od5_98 :
    m9sc_08b_odBoxOk 5
      ⟨543, 551, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od5_99 :
    m9sc_08b_odBoxOk 5
      ⟨551, 559, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od5_100 :
    m9sc_08b_odBoxOk 5
      ⟨559, 567, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od5_101 :
    m9sc_08b_odBoxOk 5
      ⟨567, 575, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od5_102 :
    m9sc_08b_odBoxOk 5
      ⟨575, 583, 64, 40, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od5_103 :
    m9sc_08b_odBoxOk 5
      ⟨583, 591, 64, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od5_104 :
    m9sc_08b_odBoxOk 5
      ⟨591, 599, 64, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od5_105 :
    m9sc_08b_odBoxOk 5
      ⟨599, 607, 64, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od5_106 :
    m9sc_08b_odBoxOk 5
      ⟨607, 623, 64, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od5_107 :
    m9sc_08b_odBoxOk 5
      ⟨623, 639, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od5_108 :
    m9sc_08b_odBoxOk 5
      ⟨639, 655, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od5_109 :
    m9sc_08b_odBoxOk 5
      ⟨655, 671, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od5_110 :
    m9sc_08b_odBoxOk 5
      ⟨671, 687, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od5_111 :
    m9sc_08b_odBoxOk 5
      ⟨687, 703, 64, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od5_112 :
    m9sc_08b_odBoxOk 5
      ⟨703, 719, 64, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od5_113 :
    m9sc_08b_odBoxOk 5
      ⟨719, 735, 64, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od5_114 :
    m9sc_08b_odBoxOk 5
      ⟨735, 751, 64, 37, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od5_115 :
    m9sc_08b_odBoxOk 5
      ⟨751, 767, 64, 37, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od5_116 :
    m9sc_08b_odBoxOk 5
      ⟨767, 783, 64, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od5_117 :
    m9sc_08b_odBoxOk 5
      ⟨783, 799, 64, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od5_118 :
    m9sc_08b_odBoxOk 5
      ⟨799, 815, 64, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od5_119 :
    m9sc_08b_odBoxOk 5
      ⟨815, 831, 64, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od5_120 :
    m9sc_08b_odBoxOk 5
      ⟨831, 847, 64, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od5_121 :
    m9sc_08b_odBoxOk 5
      ⟨847, 863, 64, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od5_122 :
    m9sc_08b_odBoxOk 5
      ⟨863, 879, 64, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od5_123 :
    m9sc_08b_odBoxOk 5
      ⟨879, 895, 64, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od5_124 :
    m9sc_08b_odBoxOk 5
      ⟨895, 911, 64, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od5_125 :
    m9sc_08b_odBoxOk 5
      ⟨911, 927, 64, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od5_126 :
    m9sc_08b_odBoxOk 5
      ⟨927, 943, 64, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od5_127 :
    m9sc_08b_odBoxOk 5
      ⟨943, 975, 64, 34, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od5_128 :
    m9sc_08b_odBoxOk 5
      ⟨975, 1007, 64, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od5_129 :
    m9sc_08b_odBoxOk 5
      ⟨1007, 1039, 64, 33, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od5_130 :
    m9sc_08b_odBoxOk 5
      ⟨1039, 1071, 64, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od5_131 :
    m9sc_08b_odBoxOk 5
      ⟨1071, 1103, 64, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od5_132 :
    m9sc_08b_odBoxOk 5
      ⟨1103, 1135, 64, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od5_133 :
    m9sc_08b_odBoxOk 5
      ⟨1135, 1167, 64, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od5_134 :
    m9sc_08b_odBoxOk 5
      ⟨1167, 1199, 64, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od5_135 :
    m9sc_08b_odBoxOk 5
      ⟨1199, 1231, 64, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od5_136 :
    m9sc_08b_odBoxOk 5
      ⟨1231, 1263, 64, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od5_137 :
    m9sc_08b_odBoxOk 5
      ⟨1263, 1295, 64, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od5_138 :
    m9sc_08b_odBoxOk 5
      ⟨1295, 1327, 64, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od5_139 :
    m9sc_08b_odBoxOk 5
      ⟨1327, 1359, 64, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od5_140 :
    m9sc_08b_odBoxOk 5
      ⟨1359, 1391, 64, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od5_141 :
    m9sc_08b_odBoxOk 5
      ⟨1391, 1423, 64, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od5_142 :
    m9sc_08b_odBoxOk 5
      ⟨1423, 1455, 64, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od5_143 :
    m9sc_08b_odBoxOk 5
      ⟨1455, 1519, 64, 26, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od5_144 :
    m9sc_08b_odBoxOk 5
      ⟨1519, 1583, 64, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od5_145 :
    m9sc_08b_odBoxOk 5
      ⟨1583, 1647, 64, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od5_146 :
    m9sc_08b_odBoxOk 5
      ⟨1647, 1711, 64, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od5_147 :
    m9sc_08b_odBoxOk 5
      ⟨1711, 1775, 64, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od5_148 :
    m9sc_08b_odBoxOk 5
      ⟨1775, 1839, 64, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od5_149 :
    m9sc_08b_odBoxOk 5
      ⟨1839, 1903, 64, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od5_150 :
    m9sc_08b_odBoxOk 5
      ⟨1903, 1967, 64, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od5_151 :
    m9sc_08b_odBoxOk 5
      ⟨1967, 2031, 64, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od5_152 :
    m9sc_08b_odBoxOk 5
      ⟨2031, 2095, 64, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od5_153 :
    m9sc_08b_odBoxOk 5
      ⟨2095, 2159, 64, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od5_154 :
    m9sc_08b_odBoxOk 5
      ⟨2159, 2223, 64, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od5_155 :
    m9sc_08b_odBoxOk 5
      ⟨2223, 2287, 64, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od5_156 :
    m9sc_08b_odBoxOk 5
      ⟨2287, 2415, 64, 13, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od5_157 :
    m9sc_08b_odBoxOk 5
      ⟨2415, 2543, 64, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od5_158 :
    m9sc_08b_odBoxOk 5
      ⟨2543, 2671, 64, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od5_159 :
    m9sc_08b_odBoxOk 5
      ⟨2671, 2799, 64, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od5_160 :
    m9sc_08b_odBoxOk 5
      ⟨2799, 2927, 64, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od5_161 :
    m9sc_08b_odBoxOk 5
      ⟨2927, 3072, 64, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od5_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9sc_08b_pPos m9sc_08b_pNeg m9sc_08b_pPosCol m9sc_08b_pNegCol
      1033 1034 2756 2757 2000 5
      48 1
      893 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9sc_08b_pPos m9sc_08b_pNeg m9sc_08b_pPosCol m9sc_08b_pNegCol
      1033 1034 2756 2757 2000 5
      48 1
      6 1 (m9sc_08b_od5_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od5_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od5_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od5_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od5_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od5_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od5_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od5_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od5_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od5_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od5_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od5_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od5_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od5_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od5_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od5_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od5_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od5_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od5_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od5_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od5_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od5_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od5_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od5_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od5_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od5_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od5_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od5_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od5_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od5_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od5_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od5_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od5_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od5_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od5_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od5_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od5_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od5_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od5_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od5_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od5_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od5_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od5_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od5_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od5_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od5_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od5_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od5_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od5_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od5_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od5_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od5_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od5_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od5_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od5_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od5_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od5_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od5_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od5_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od5_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od5_59 <|
  hr
private theorem m9sc_08b_od5_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9sc_08b_pPos m9sc_08b_pNeg m9sc_08b_pPosCol m9sc_08b_pNegCol
      1033 1034 2756 2757 2000 5
      48 1
      831 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9sc_08b_pPos m9sc_08b_pNeg m9sc_08b_pPosCol m9sc_08b_pNegCol
      1033 1034 2756 2757 2000 5
      48 1
      893 128 (m9sc_08b_od5_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od5_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od5_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od5_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od5_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od5_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od5_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od5_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od5_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od5_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od5_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od5_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od5_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od5_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od5_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od5_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od5_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od5_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od5_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od5_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od5_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od5_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od5_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od5_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od5_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od5_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od5_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od5_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od5_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od5_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od5_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od5_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od5_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od5_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od5_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od5_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od5_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od5_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od5_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od5_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od5_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od5_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od5_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od5_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od5_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od5_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od5_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od5_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od5_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od5_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od5_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od5_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od5_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od5_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od5_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od5_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od5_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od5_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od5_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od5_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od5_119 <|
  hr
private theorem m9sc_08b_od5_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9sc_08b_pPos m9sc_08b_pNeg m9sc_08b_pPosCol m9sc_08b_pNegCol
      1033 1034 2756 2757 2000 5
      48 1
      831 64 m9sc_08b_od5_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od5_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od5_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od5_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od5_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od5_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od5_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od5_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od5_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od5_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od5_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od5_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od5_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od5_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od5_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od5_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od5_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od5_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od5_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od5_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od5_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od5_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od5_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od5_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od5_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od5_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od5_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od5_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od5_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od5_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od5_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od5_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od5_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od5_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od5_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od5_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od5_155 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od5_156 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od5_157 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od5_158 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od5_159 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od5_160 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od5_161 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m9sc_08b_od5_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9sc_08b_pPos m9sc_08b_pNeg m9sc_08b_pPosCol m9sc_08b_pNegCol
      1033 1034 2756 2757 2000 5
      48 1
      6 1 m9sc_08b_od5_boxes = true :=
  m9sc_08b_od5_ok_s0 <|
  m9sc_08b_od5_ok_s1 <|
  m9sc_08b_od5_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
