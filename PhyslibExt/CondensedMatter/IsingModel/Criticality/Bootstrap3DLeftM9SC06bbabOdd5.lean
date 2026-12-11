/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9SC06bbabCore

/-!
# Mixed Odd Chunk 5 for `[0.516875,0.517]x[1.377,1.37725]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [5..5]` for `m9sc_06bbab` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9sc_06bbab_od5_0 :
    m9sc_06bbab_odBoxOk 5
      ⟨96, 97, 16, 42, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od5_1 :
    m9sc_06bbab_odBoxOk 5
      ⟨97, 98, 16, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od5_2 :
    m9sc_06bbab_odBoxOk 5
      ⟨196, 197, 32, 42, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od5_3 :
    m9sc_06bbab_odBoxOk 5
      ⟨197, 198, 32, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od5_4 :
    m9sc_06bbab_odBoxOk 5
      ⟨198, 199, 32, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od5_5 :
    m9sc_06bbab_odBoxOk 5
      ⟨199, 200, 32, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od5_6 :
    m9sc_06bbab_odBoxOk 5
      ⟨200, 201, 32, 42, 15, 4, true⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od5_7 :
    m9sc_06bbab_odBoxOk 5
      ⟨402, 403, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od5_8 :
    m9sc_06bbab_odBoxOk 5
      ⟨403, 404, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od5_9 :
    m9sc_06bbab_odBoxOk 5
      ⟨404, 405, 64, 42, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od5_10 :
    m9sc_06bbab_odBoxOk 5
      ⟨810, 811, 128, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od5_11 :
    m9sc_06bbab_odBoxOk 5
      ⟨811, 812, 128, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od5_12 :
    m9sc_06bbab_odBoxOk 5
      ⟨812, 813, 128, 42, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od5_13 :
    m9sc_06bbab_odBoxOk 5
      ⟨813, 814, 128, 42, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od5_14 :
    m9sc_06bbab_odBoxOk 5
      ⟨1628, 1629, 256, 48, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od5_15 :
    m9sc_06bbab_odBoxOk 5
      ⟨1629, 1630, 256, 48, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od5_16 :
    m9sc_06bbab_odBoxOk 5
      ⟨1630, 1631, 256, 48, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od5_17 :
    m9sc_06bbab_odBoxOk 5
      ⟨1631, 1632, 256, 48, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od5_18 :
    m9sc_06bbab_odBoxOk 5
      ⟨1632, 1633, 256, 48, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od5_19 :
    m9sc_06bbab_odBoxOk 5
      ⟨1633, 1634, 256, 48, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od5_20 :
    m9sc_06bbab_odBoxOk 5
      ⟨1634, 1635, 256, 48, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od5_21 :
    m9sc_06bbab_odBoxOk 5
      ⟨1635, 1636, 256, 48, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od5_22 :
    m9sc_06bbab_odBoxOk 5
      ⟨818, 819, 128, 42, 17, 1, true⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od5_23 :
    m9sc_06bbab_odBoxOk 5
      ⟨819, 820, 128, 42, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od5_24 :
    m9sc_06bbab_odBoxOk 5
      ⟨820, 821, 128, 42, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od5_25 :
    m9sc_06bbab_odBoxOk 5
      ⟨821, 822, 128, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od5_26 :
    m9sc_06bbab_odBoxOk 5
      ⟨822, 823, 128, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od5_27 :
    m9sc_06bbab_odBoxOk 5
      ⟨823, 825, 128, 42, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od5_28 :
    m9sc_06bbab_odBoxOk 5
      ⟨825, 827, 128, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od5_29 :
    m9sc_06bbab_odBoxOk 5
      ⟨827, 829, 128, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od5_30 :
    m9sc_06bbab_odBoxOk 5
      ⟨829, 831, 128, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od5_31 :
    m9sc_06bbab_odBoxOk 5
      ⟨831, 833, 128, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od5_32 :
    m9sc_06bbab_odBoxOk 5
      ⟨833, 835, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od5_33 :
    m9sc_06bbab_odBoxOk 5
      ⟨835, 837, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od5_34 :
    m9sc_06bbab_odBoxOk 5
      ⟨837, 839, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od5_35 :
    m9sc_06bbab_odBoxOk 5
      ⟨839, 841, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od5_36 :
    m9sc_06bbab_odBoxOk 5
      ⟨841, 843, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od5_37 :
    m9sc_06bbab_odBoxOk 5
      ⟨843, 845, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od5_38 :
    m9sc_06bbab_odBoxOk 5
      ⟨845, 847, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od5_39 :
    m9sc_06bbab_odBoxOk 5
      ⟨847, 849, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od5_40 :
    m9sc_06bbab_odBoxOk 5
      ⟨849, 851, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od5_41 :
    m9sc_06bbab_odBoxOk 5
      ⟨851, 853, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od5_42 :
    m9sc_06bbab_odBoxOk 5
      ⟨853, 855, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od5_43 :
    m9sc_06bbab_odBoxOk 5
      ⟨855, 857, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od5_44 :
    m9sc_06bbab_odBoxOk 5
      ⟨857, 859, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od5_45 :
    m9sc_06bbab_odBoxOk 5
      ⟨859, 861, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od5_46 :
    m9sc_06bbab_odBoxOk 5
      ⟨861, 863, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od5_47 :
    m9sc_06bbab_odBoxOk 5
      ⟨863, 865, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od5_48 :
    m9sc_06bbab_odBoxOk 5
      ⟨865, 867, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od5_49 :
    m9sc_06bbab_odBoxOk 5
      ⟨867, 869, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od5_50 :
    m9sc_06bbab_odBoxOk 5
      ⟨869, 871, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od5_51 :
    m9sc_06bbab_odBoxOk 5
      ⟨871, 873, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od5_52 :
    m9sc_06bbab_odBoxOk 5
      ⟨873, 875, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od5_53 :
    m9sc_06bbab_odBoxOk 5
      ⟨875, 877, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od5_54 :
    m9sc_06bbab_odBoxOk 5
      ⟨877, 879, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od5_55 :
    m9sc_06bbab_odBoxOk 5
      ⟨879, 881, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od5_56 :
    m9sc_06bbab_odBoxOk 5
      ⟨881, 883, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od5_57 :
    m9sc_06bbab_odBoxOk 5
      ⟨883, 885, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od5_58 :
    m9sc_06bbab_odBoxOk 5
      ⟨885, 887, 128, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od5_59 :
    m9sc_06bbab_odBoxOk 5
      ⟨887, 888, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od5_60 :
    m9sc_06bbab_odBoxOk 5
      ⟨888, 889, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od5_61 :
    m9sc_06bbab_odBoxOk 5
      ⟨889, 890, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od5_62 :
    m9sc_06bbab_odBoxOk 5
      ⟨890, 891, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od5_63 :
    m9sc_06bbab_odBoxOk 5
      ⟨891, 892, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od5_64 :
    m9sc_06bbab_odBoxOk 5
      ⟨892, 893, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od5_65 :
    m9sc_06bbab_odBoxOk 5
      ⟨893, 894, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od5_66 :
    m9sc_06bbab_odBoxOk 5
      ⟨894, 895, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od5_67 :
    m9sc_06bbab_odBoxOk 5
      ⟨895, 896, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od5_68 :
    m9sc_06bbab_odBoxOk 5
      ⟨896, 897, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od5_69 :
    m9sc_06bbab_odBoxOk 5
      ⟨897, 898, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od5_70 :
    m9sc_06bbab_odBoxOk 5
      ⟨898, 899, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od5_71 :
    m9sc_06bbab_odBoxOk 5
      ⟨899, 900, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od5_72 :
    m9sc_06bbab_odBoxOk 5
      ⟨450, 451, 64, 41, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od5_73 :
    m9sc_06bbab_odBoxOk 5
      ⟨451, 452, 64, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od5_74 :
    m9sc_06bbab_odBoxOk 5
      ⟨452, 453, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od5_75 :
    m9sc_06bbab_odBoxOk 5
      ⟨453, 454, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od5_76 :
    m9sc_06bbab_odBoxOk 5
      ⟨454, 455, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od5_77 :
    m9sc_06bbab_odBoxOk 5
      ⟨455, 456, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od5_78 :
    m9sc_06bbab_odBoxOk 5
      ⟨456, 457, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od5_79 :
    m9sc_06bbab_odBoxOk 5
      ⟨457, 458, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od5_80 :
    m9sc_06bbab_odBoxOk 5
      ⟨229, 230, 32, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od5_81 :
    m9sc_06bbab_odBoxOk 5
      ⟨230, 231, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od5_82 :
    m9sc_06bbab_odBoxOk 5
      ⟨231, 232, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od5_83 :
    m9sc_06bbab_odBoxOk 5
      ⟨232, 233, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od5_84 :
    m9sc_06bbab_odBoxOk 5
      ⟨233, 234, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od5_85 :
    m9sc_06bbab_odBoxOk 5
      ⟨234, 235, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od5_86 :
    m9sc_06bbab_odBoxOk 5
      ⟨235, 236, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od5_87 :
    m9sc_06bbab_odBoxOk 5
      ⟨236, 237, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od5_88 :
    m9sc_06bbab_odBoxOk 5
      ⟨237, 239, 32, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od5_89 :
    m9sc_06bbab_odBoxOk 5
      ⟨239, 241, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od5_90 :
    m9sc_06bbab_odBoxOk 5
      ⟨241, 243, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od5_91 :
    m9sc_06bbab_odBoxOk 5
      ⟨243, 245, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od5_92 :
    m9sc_06bbab_odBoxOk 5
      ⟨245, 247, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od5_93 :
    m9sc_06bbab_odBoxOk 5
      ⟨247, 249, 32, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od5_94 :
    m9sc_06bbab_odBoxOk 5
      ⟨249, 251, 32, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od5_95 :
    m9sc_06bbab_odBoxOk 5
      ⟨251, 253, 32, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od5_96 :
    m9sc_06bbab_odBoxOk 5
      ⟨253, 255, 32, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od5_97 :
    m9sc_06bbab_odBoxOk 5
      ⟨255, 259, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od5_98 :
    m9sc_06bbab_odBoxOk 5
      ⟨259, 263, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od5_99 :
    m9sc_06bbab_odBoxOk 5
      ⟨263, 267, 32, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od5_100 :
    m9sc_06bbab_odBoxOk 5
      ⟨267, 271, 32, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od5_101 :
    m9sc_06bbab_odBoxOk 5
      ⟨271, 275, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od5_102 :
    m9sc_06bbab_odBoxOk 5
      ⟨275, 279, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od5_103 :
    m9sc_06bbab_odBoxOk 5
      ⟨279, 283, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od5_104 :
    m9sc_06bbab_odBoxOk 5
      ⟨283, 287, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od5_105 :
    m9sc_06bbab_odBoxOk 5
      ⟨287, 291, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od5_106 :
    m9sc_06bbab_odBoxOk 5
      ⟨291, 295, 32, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od5_107 :
    m9sc_06bbab_odBoxOk 5
      ⟨295, 299, 32, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od5_108 :
    m9sc_06bbab_odBoxOk 5
      ⟨299, 303, 32, 39, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od5_109 :
    m9sc_06bbab_odBoxOk 5
      ⟨303, 311, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od5_110 :
    m9sc_06bbab_odBoxOk 5
      ⟨311, 319, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od5_111 :
    m9sc_06bbab_odBoxOk 5
      ⟨319, 327, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od5_112 :
    m9sc_06bbab_odBoxOk 5
      ⟨327, 335, 32, 38, 9, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od5_113 :
    m9sc_06bbab_odBoxOk 5
      ⟨335, 343, 32, 38, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od5_114 :
    m9sc_06bbab_odBoxOk 5
      ⟨343, 351, 32, 38, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od5_115 :
    m9sc_06bbab_odBoxOk 5
      ⟨351, 359, 32, 38, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od5_116 :
    m9sc_06bbab_odBoxOk 5
      ⟨359, 367, 32, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od5_117 :
    m9sc_06bbab_odBoxOk 5
      ⟨367, 375, 32, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od5_118 :
    m9sc_06bbab_odBoxOk 5
      ⟨375, 383, 32, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od5_119 :
    m9sc_06bbab_odBoxOk 5
      ⟨383, 391, 32, 37, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od5_120 :
    m9sc_06bbab_odBoxOk 5
      ⟨391, 399, 32, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od5_121 :
    m9sc_06bbab_odBoxOk 5
      ⟨399, 407, 32, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od5_122 :
    m9sc_06bbab_odBoxOk 5
      ⟨407, 415, 32, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od5_123 :
    m9sc_06bbab_odBoxOk 5
      ⟨415, 423, 32, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od5_124 :
    m9sc_06bbab_odBoxOk 5
      ⟨423, 431, 32, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od5_125 :
    m9sc_06bbab_odBoxOk 5
      ⟨431, 439, 32, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od5_126 :
    m9sc_06bbab_odBoxOk 5
      ⟨439, 447, 32, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od5_127 :
    m9sc_06bbab_odBoxOk 5
      ⟨447, 455, 32, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od5_128 :
    m9sc_06bbab_odBoxOk 5
      ⟨455, 463, 32, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od5_129 :
    m9sc_06bbab_odBoxOk 5
      ⟨463, 471, 32, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od5_130 :
    m9sc_06bbab_odBoxOk 5
      ⟨471, 487, 32, 34, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od5_131 :
    m9sc_06bbab_odBoxOk 5
      ⟨487, 503, 32, 33, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od5_132 :
    m9sc_06bbab_odBoxOk 5
      ⟨503, 519, 32, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od5_133 :
    m9sc_06bbab_odBoxOk 5
      ⟨519, 535, 32, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od5_134 :
    m9sc_06bbab_odBoxOk 5
      ⟨535, 551, 32, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od5_135 :
    m9sc_06bbab_odBoxOk 5
      ⟨551, 567, 32, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od5_136 :
    m9sc_06bbab_odBoxOk 5
      ⟨567, 583, 32, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od5_137 :
    m9sc_06bbab_odBoxOk 5
      ⟨583, 599, 32, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od5_138 :
    m9sc_06bbab_odBoxOk 5
      ⟨599, 615, 32, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od5_139 :
    m9sc_06bbab_odBoxOk 5
      ⟨615, 631, 32, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od5_140 :
    m9sc_06bbab_odBoxOk 5
      ⟨631, 647, 32, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od5_141 :
    m9sc_06bbab_odBoxOk 5
      ⟨647, 663, 32, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od5_142 :
    m9sc_06bbab_odBoxOk 5
      ⟨663, 679, 32, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od5_143 :
    m9sc_06bbab_odBoxOk 5
      ⟨679, 695, 32, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od5_144 :
    m9sc_06bbab_odBoxOk 5
      ⟨695, 711, 32, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od5_145 :
    m9sc_06bbab_odBoxOk 5
      ⟨711, 727, 32, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od5_146 :
    m9sc_06bbab_odBoxOk 5
      ⟨727, 759, 32, 26, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od5_147 :
    m9sc_06bbab_odBoxOk 5
      ⟨759, 791, 32, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od5_148 :
    m9sc_06bbab_odBoxOk 5
      ⟨791, 823, 32, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od5_149 :
    m9sc_06bbab_odBoxOk 5
      ⟨823, 855, 32, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od5_150 :
    m9sc_06bbab_odBoxOk 5
      ⟨855, 887, 32, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od5_151 :
    m9sc_06bbab_odBoxOk 5
      ⟨887, 919, 32, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od5_152 :
    m9sc_06bbab_odBoxOk 5
      ⟨919, 951, 32, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od5_153 :
    m9sc_06bbab_odBoxOk 5
      ⟨951, 983, 32, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od5_154 :
    m9sc_06bbab_odBoxOk 5
      ⟨983, 1015, 32, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od5_155 :
    m9sc_06bbab_odBoxOk 5
      ⟨1015, 1047, 32, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od5_156 :
    m9sc_06bbab_odBoxOk 5
      ⟨1047, 1079, 32, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od5_157 :
    m9sc_06bbab_odBoxOk 5
      ⟨1079, 1111, 32, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od5_158 :
    m9sc_06bbab_odBoxOk 5
      ⟨1111, 1143, 32, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od5_159 :
    m9sc_06bbab_odBoxOk 5
      ⟨1143, 1207, 32, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od5_160 :
    m9sc_06bbab_odBoxOk 5
      ⟨1207, 1271, 32, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od5_161 :
    m9sc_06bbab_odBoxOk 5
      ⟨1271, 1335, 32, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od5_162 :
    m9sc_06bbab_odBoxOk 5
      ⟨1335, 1399, 32, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od5_163 :
    m9sc_06bbab_odBoxOk 5
      ⟨1399, 1463, 32, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od5_164 :
    m9sc_06bbab_odBoxOk 5
      ⟨1463, 1536, 32, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od5_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9sc_06bbab_pPos m9sc_06bbab_pNeg m9sc_06bbab_pPosCol m9sc_06bbab_pNegCol
      4135 4136 11016 11018 8000 5
      48 1
      888 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9sc_06bbab_pPos m9sc_06bbab_pNeg m9sc_06bbab_pPosCol m9sc_06bbab_pNegCol
      4135 4136 11016 11018 8000 5
      48 1
      6 1 (m9sc_06bbab_od5_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od5_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od5_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od5_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od5_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od5_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od5_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od5_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od5_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od5_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od5_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od5_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od5_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od5_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od5_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od5_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od5_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od5_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od5_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od5_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od5_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od5_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od5_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od5_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od5_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od5_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od5_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od5_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od5_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od5_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od5_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od5_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od5_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od5_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od5_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od5_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od5_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od5_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od5_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od5_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od5_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od5_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od5_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od5_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od5_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od5_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od5_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od5_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od5_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od5_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od5_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od5_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od5_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od5_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od5_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od5_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od5_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od5_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od5_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od5_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od5_59 <|
  hr
private theorem m9sc_06bbab_od5_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9sc_06bbab_pPos m9sc_06bbab_pNeg m9sc_06bbab_pPosCol m9sc_06bbab_pNegCol
      4135 4136 11016 11018 8000 5
      48 1
      391 32 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9sc_06bbab_pPos m9sc_06bbab_pNeg m9sc_06bbab_pPosCol m9sc_06bbab_pNegCol
      4135 4136 11016 11018 8000 5
      48 1
      888 128 (m9sc_06bbab_od5_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od5_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od5_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od5_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od5_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od5_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od5_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od5_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od5_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od5_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od5_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od5_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od5_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od5_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od5_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od5_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od5_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od5_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od5_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od5_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od5_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od5_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od5_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od5_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od5_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od5_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od5_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od5_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od5_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od5_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od5_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od5_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od5_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od5_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od5_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od5_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od5_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od5_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od5_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od5_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od5_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od5_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od5_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od5_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od5_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od5_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od5_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od5_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od5_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od5_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od5_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od5_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od5_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od5_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od5_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od5_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od5_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od5_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od5_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od5_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od5_119 <|
  hr
private theorem m9sc_06bbab_od5_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9sc_06bbab_pPos m9sc_06bbab_pNeg m9sc_06bbab_pPosCol m9sc_06bbab_pNegCol
      4135 4136 11016 11018 8000 5
      48 1
      391 32 m9sc_06bbab_od5_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od5_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od5_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od5_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od5_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od5_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od5_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od5_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od5_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od5_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od5_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od5_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od5_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od5_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od5_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od5_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od5_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od5_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od5_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od5_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od5_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od5_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od5_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od5_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od5_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od5_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od5_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od5_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od5_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od5_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od5_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od5_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od5_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od5_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od5_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od5_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od5_155 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od5_156 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od5_157 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od5_158 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od5_159 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od5_160 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od5_161 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od5_162 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od5_163 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbab_od5_164 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m9sc_06bbab_od5_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9sc_06bbab_pPos m9sc_06bbab_pNeg m9sc_06bbab_pPosCol m9sc_06bbab_pNegCol
      4135 4136 11016 11018 8000 5
      48 1
      6 1 m9sc_06bbab_od5_boxes = true :=
  m9sc_06bbab_od5_ok_s0 <|
  m9sc_06bbab_od5_ok_s1 <|
  m9sc_06bbab_od5_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
