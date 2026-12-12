/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T0606bbaCore

/-!
# Mixed Odd Chunk 5 for `[0.51675,0.517]x[1.395,1.39525]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [5..5]` for `m9t06_06bba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9t06_06bba_od5_0 :
    m9t06_06bba_odBoxOk 5
      ⟨96, 97, 16, 42, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9t06_06bba_od5_1 :
    m9t06_06bba_odBoxOk 5
      ⟨97, 98, 16, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m9t06_06bba_od5_2 :
    m9t06_06bba_odBoxOk 5
      ⟨98, 99, 16, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t06_06bba_od5_3 :
    m9t06_06bba_odBoxOk 5
      ⟨198, 199, 32, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m9t06_06bba_od5_4 :
    m9t06_06bba_odBoxOk 5
      ⟨199, 200, 32, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m9t06_06bba_od5_5 :
    m9t06_06bba_odBoxOk 5
      ⟨200, 201, 32, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t06_06bba_od5_6 :
    m9t06_06bba_odBoxOk 5
      ⟨201, 202, 32, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t06_06bba_od5_7 :
    m9t06_06bba_odBoxOk 5
      ⟨202, 203, 32, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t06_06bba_od5_8 :
    m9t06_06bba_odBoxOk 5
      ⟨203, 204, 32, 42, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9t06_06bba_od5_9 :
    m9t06_06bba_odBoxOk 5
      ⟨408, 409, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t06_06bba_od5_10 :
    m9t06_06bba_odBoxOk 5
      ⟨409, 410, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t06_06bba_od5_11 :
    m9t06_06bba_odBoxOk 5
      ⟨410, 411, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t06_06bba_od5_12 :
    m9t06_06bba_odBoxOk 5
      ⟨411, 412, 64, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9t06_06bba_od5_13 :
    m9t06_06bba_odBoxOk 5
      ⟨412, 413, 64, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9t06_06bba_od5_14 :
    m9t06_06bba_odBoxOk 5
      ⟨413, 414, 64, 42, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9t06_06bba_od5_15 :
    m9t06_06bba_odBoxOk 5
      ⟨414, 415, 64, 42, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9t06_06bba_od5_16 :
    m9t06_06bba_odBoxOk 5
      ⟨415, 416, 64, 42, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9t06_06bba_od5_17 :
    m9t06_06bba_odBoxOk 5
      ⟨832, 833, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bba_od5_18 :
    m9t06_06bba_odBoxOk 5
      ⟨833, 834, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bba_od5_19 :
    m9t06_06bba_odBoxOk 5
      ⟨834, 835, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bba_od5_20 :
    m9t06_06bba_odBoxOk 5
      ⟨835, 836, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bba_od5_21 :
    m9t06_06bba_odBoxOk 5
      ⟨836, 837, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bba_od5_22 :
    m9t06_06bba_odBoxOk 5
      ⟨837, 838, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bba_od5_23 :
    m9t06_06bba_odBoxOk 5
      ⟨838, 839, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bba_od5_24 :
    m9t06_06bba_odBoxOk 5
      ⟨839, 840, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bba_od5_25 :
    m9t06_06bba_odBoxOk 5
      ⟨840, 841, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bba_od5_26 :
    m9t06_06bba_odBoxOk 5
      ⟨841, 842, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bba_od5_27 :
    m9t06_06bba_odBoxOk 5
      ⟨842, 843, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bba_od5_28 :
    m9t06_06bba_odBoxOk 5
      ⟨843, 844, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bba_od5_29 :
    m9t06_06bba_odBoxOk 5
      ⟨844, 845, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bba_od5_30 :
    m9t06_06bba_odBoxOk 5
      ⟨845, 846, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bba_od5_31 :
    m9t06_06bba_odBoxOk 5
      ⟨846, 847, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bba_od5_32 :
    m9t06_06bba_odBoxOk 5
      ⟨847, 848, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bba_od5_33 :
    m9t06_06bba_odBoxOk 5
      ⟨848, 849, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bba_od5_34 :
    m9t06_06bba_odBoxOk 5
      ⟨849, 850, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bba_od5_35 :
    m9t06_06bba_odBoxOk 5
      ⟨850, 851, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bba_od5_36 :
    m9t06_06bba_odBoxOk 5
      ⟨851, 852, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bba_od5_37 :
    m9t06_06bba_odBoxOk 5
      ⟨852, 853, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bba_od5_38 :
    m9t06_06bba_odBoxOk 5
      ⟨853, 854, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bba_od5_39 :
    m9t06_06bba_odBoxOk 5
      ⟨854, 855, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bba_od5_40 :
    m9t06_06bba_odBoxOk 5
      ⟨855, 856, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bba_od5_41 :
    m9t06_06bba_odBoxOk 5
      ⟨856, 857, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bba_od5_42 :
    m9t06_06bba_odBoxOk 5
      ⟨857, 858, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bba_od5_43 :
    m9t06_06bba_odBoxOk 5
      ⟨858, 859, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bba_od5_44 :
    m9t06_06bba_odBoxOk 5
      ⟨859, 860, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bba_od5_45 :
    m9t06_06bba_odBoxOk 5
      ⟨860, 861, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bba_od5_46 :
    m9t06_06bba_odBoxOk 5
      ⟨861, 862, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bba_od5_47 :
    m9t06_06bba_odBoxOk 5
      ⟨862, 863, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bba_od5_48 :
    m9t06_06bba_odBoxOk 5
      ⟨863, 864, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bba_od5_49 :
    m9t06_06bba_odBoxOk 5
      ⟨864, 865, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bba_od5_50 :
    m9t06_06bba_odBoxOk 5
      ⟨865, 866, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bba_od5_51 :
    m9t06_06bba_odBoxOk 5
      ⟨866, 867, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bba_od5_52 :
    m9t06_06bba_odBoxOk 5
      ⟨867, 868, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bba_od5_53 :
    m9t06_06bba_odBoxOk 5
      ⟨868, 869, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bba_od5_54 :
    m9t06_06bba_odBoxOk 5
      ⟨869, 870, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bba_od5_55 :
    m9t06_06bba_odBoxOk 5
      ⟨870, 871, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bba_od5_56 :
    m9t06_06bba_odBoxOk 5
      ⟨871, 872, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bba_od5_57 :
    m9t06_06bba_odBoxOk 5
      ⟨872, 873, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bba_od5_58 :
    m9t06_06bba_odBoxOk 5
      ⟨873, 874, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bba_od5_59 :
    m9t06_06bba_odBoxOk 5
      ⟨874, 875, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bba_od5_60 :
    m9t06_06bba_odBoxOk 5
      ⟨875, 876, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bba_od5_61 :
    m9t06_06bba_odBoxOk 5
      ⟨876, 877, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bba_od5_62 :
    m9t06_06bba_odBoxOk 5
      ⟨877, 878, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bba_od5_63 :
    m9t06_06bba_odBoxOk 5
      ⟨878, 879, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bba_od5_64 :
    m9t06_06bba_odBoxOk 5
      ⟨879, 880, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bba_od5_65 :
    m9t06_06bba_odBoxOk 5
      ⟨880, 881, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bba_od5_66 :
    m9t06_06bba_odBoxOk 5
      ⟨881, 882, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bba_od5_67 :
    m9t06_06bba_odBoxOk 5
      ⟨882, 883, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bba_od5_68 :
    m9t06_06bba_odBoxOk 5
      ⟨883, 884, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bba_od5_69 :
    m9t06_06bba_odBoxOk 5
      ⟨884, 885, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bba_od5_70 :
    m9t06_06bba_odBoxOk 5
      ⟨885, 886, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bba_od5_71 :
    m9t06_06bba_odBoxOk 5
      ⟨886, 887, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bba_od5_72 :
    m9t06_06bba_odBoxOk 5
      ⟨887, 888, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bba_od5_73 :
    m9t06_06bba_odBoxOk 5
      ⟨888, 889, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bba_od5_74 :
    m9t06_06bba_odBoxOk 5
      ⟨889, 890, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bba_od5_75 :
    m9t06_06bba_odBoxOk 5
      ⟨890, 891, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bba_od5_76 :
    m9t06_06bba_odBoxOk 5
      ⟨891, 892, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bba_od5_77 :
    m9t06_06bba_odBoxOk 5
      ⟨892, 893, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bba_od5_78 :
    m9t06_06bba_odBoxOk 5
      ⟨893, 894, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bba_od5_79 :
    m9t06_06bba_odBoxOk 5
      ⟨894, 895, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bba_od5_80 :
    m9t06_06bba_odBoxOk 5
      ⟨895, 896, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bba_od5_81 :
    m9t06_06bba_odBoxOk 5
      ⟨896, 897, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bba_od5_82 :
    m9t06_06bba_odBoxOk 5
      ⟨897, 898, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bba_od5_83 :
    m9t06_06bba_odBoxOk 5
      ⟨898, 899, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bba_od5_84 :
    m9t06_06bba_odBoxOk 5
      ⟨899, 900, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bba_od5_85 :
    m9t06_06bba_odBoxOk 5
      ⟨450, 451, 64, 41, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bba_od5_86 :
    m9t06_06bba_odBoxOk 5
      ⟨451, 452, 64, 41, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bba_od5_87 :
    m9t06_06bba_odBoxOk 5
      ⟨452, 453, 64, 41, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bba_od5_88 :
    m9t06_06bba_odBoxOk 5
      ⟨453, 454, 64, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bba_od5_89 :
    m9t06_06bba_odBoxOk 5
      ⟨454, 455, 64, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bba_od5_90 :
    m9t06_06bba_odBoxOk 5
      ⟨455, 456, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bba_od5_91 :
    m9t06_06bba_odBoxOk 5
      ⟨456, 457, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bba_od5_92 :
    m9t06_06bba_odBoxOk 5
      ⟨457, 458, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bba_od5_93 :
    m9t06_06bba_odBoxOk 5
      ⟨458, 459, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bba_od5_94 :
    m9t06_06bba_odBoxOk 5
      ⟨459, 460, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bba_od5_95 :
    m9t06_06bba_odBoxOk 5
      ⟨460, 461, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bba_od5_96 :
    m9t06_06bba_odBoxOk 5
      ⟨461, 462, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bba_od5_97 :
    m9t06_06bba_odBoxOk 5
      ⟨231, 232, 32, 41, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bba_od5_98 :
    m9t06_06bba_odBoxOk 5
      ⟨232, 233, 32, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bba_od5_99 :
    m9t06_06bba_odBoxOk 5
      ⟨233, 234, 32, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bba_od5_100 :
    m9t06_06bba_odBoxOk 5
      ⟨234, 235, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bba_od5_101 :
    m9t06_06bba_odBoxOk 5
      ⟨235, 236, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bba_od5_102 :
    m9t06_06bba_odBoxOk 5
      ⟨236, 237, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bba_od5_103 :
    m9t06_06bba_odBoxOk 5
      ⟨237, 238, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bba_od5_104 :
    m9t06_06bba_odBoxOk 5
      ⟨238, 239, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bba_od5_105 :
    m9t06_06bba_odBoxOk 5
      ⟨239, 240, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bba_od5_106 :
    m9t06_06bba_odBoxOk 5
      ⟨240, 241, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bba_od5_107 :
    m9t06_06bba_odBoxOk 5
      ⟨241, 242, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bba_od5_108 :
    m9t06_06bba_odBoxOk 5
      ⟨121, 122, 16, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bba_od5_109 :
    m9t06_06bba_odBoxOk 5
      ⟨122, 123, 16, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bba_od5_110 :
    m9t06_06bba_odBoxOk 5
      ⟨123, 124, 16, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bba_od5_111 :
    m9t06_06bba_odBoxOk 5
      ⟨124, 125, 16, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bba_od5_112 :
    m9t06_06bba_odBoxOk 5
      ⟨125, 126, 16, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bba_od5_113 :
    m9t06_06bba_odBoxOk 5
      ⟨126, 127, 16, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bba_od5_114 :
    m9t06_06bba_odBoxOk 5
      ⟨127, 128, 16, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bba_od5_115 :
    m9t06_06bba_odBoxOk 5
      ⟨128, 129, 16, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bba_od5_116 :
    m9t06_06bba_odBoxOk 5
      ⟨129, 130, 16, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bba_od5_117 :
    m9t06_06bba_odBoxOk 5
      ⟨130, 131, 16, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bba_od5_118 :
    m9t06_06bba_odBoxOk 5
      ⟨131, 132, 16, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bba_od5_119 :
    m9t06_06bba_odBoxOk 5
      ⟨66, 67, 8, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bba_od5_120 :
    m9t06_06bba_odBoxOk 5
      ⟨67, 68, 8, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bba_od5_121 :
    m9t06_06bba_odBoxOk 5
      ⟨68, 69, 8, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bba_od5_122 :
    m9t06_06bba_odBoxOk 5
      ⟨69, 70, 8, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bba_od5_123 :
    m9t06_06bba_odBoxOk 5
      ⟨70, 71, 8, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bba_od5_124 :
    m9t06_06bba_odBoxOk 5
      ⟨71, 72, 8, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bba_od5_125 :
    m9t06_06bba_odBoxOk 5
      ⟨72, 73, 8, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bba_od5_126 :
    m9t06_06bba_odBoxOk 5
      ⟨73, 74, 8, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bba_od5_127 :
    m9t06_06bba_odBoxOk 5
      ⟨74, 75, 8, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bba_od5_128 :
    m9t06_06bba_odBoxOk 5
      ⟨75, 76, 8, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bba_od5_129 :
    m9t06_06bba_odBoxOk 5
      ⟨76, 77, 8, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bba_od5_130 :
    m9t06_06bba_odBoxOk 5
      ⟨77, 78, 8, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bba_od5_131 :
    m9t06_06bba_odBoxOk 5
      ⟨78, 79, 8, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bba_od5_132 :
    m9t06_06bba_odBoxOk 5
      ⟨79, 80, 8, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bba_od5_133 :
    m9t06_06bba_odBoxOk 5
      ⟨80, 81, 8, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bba_od5_134 :
    m9t06_06bba_odBoxOk 5
      ⟨81, 83, 8, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bba_od5_135 :
    m9t06_06bba_odBoxOk 5
      ⟨83, 85, 8, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bba_od5_136 :
    m9t06_06bba_odBoxOk 5
      ⟨85, 87, 8, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bba_od5_137 :
    m9t06_06bba_odBoxOk 5
      ⟨87, 89, 8, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bba_od5_138 :
    m9t06_06bba_odBoxOk 5
      ⟨89, 91, 8, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bba_od5_139 :
    m9t06_06bba_odBoxOk 5
      ⟨91, 93, 8, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bba_od5_140 :
    m9t06_06bba_odBoxOk 5
      ⟨93, 95, 8, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bba_od5_141 :
    m9t06_06bba_odBoxOk 5
      ⟨95, 97, 8, 37, 9, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bba_od5_142 :
    m9t06_06bba_odBoxOk 5
      ⟨97, 99, 8, 36, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bba_od5_143 :
    m9t06_06bba_odBoxOk 5
      ⟨99, 101, 8, 36, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bba_od5_144 :
    m9t06_06bba_odBoxOk 5
      ⟨101, 103, 8, 36, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bba_od5_145 :
    m9t06_06bba_odBoxOk 5
      ⟨103, 105, 8, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bba_od5_146 :
    m9t06_06bba_odBoxOk 5
      ⟨105, 107, 8, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bba_od5_147 :
    m9t06_06bba_odBoxOk 5
      ⟨107, 109, 8, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bba_od5_148 :
    m9t06_06bba_odBoxOk 5
      ⟨109, 111, 8, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bba_od5_149 :
    m9t06_06bba_odBoxOk 5
      ⟨111, 113, 8, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bba_od5_150 :
    m9t06_06bba_odBoxOk 5
      ⟨113, 115, 8, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bba_od5_151 :
    m9t06_06bba_odBoxOk 5
      ⟨115, 117, 8, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bba_od5_152 :
    m9t06_06bba_odBoxOk 5
      ⟨117, 119, 8, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bba_od5_153 :
    m9t06_06bba_odBoxOk 5
      ⟨119, 123, 8, 34, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bba_od5_154 :
    m9t06_06bba_odBoxOk 5
      ⟨123, 127, 8, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bba_od5_155 :
    m9t06_06bba_odBoxOk 5
      ⟨127, 131, 8, 33, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bba_od5_156 :
    m9t06_06bba_odBoxOk 5
      ⟨131, 135, 8, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bba_od5_157 :
    m9t06_06bba_odBoxOk 5
      ⟨135, 139, 8, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bba_od5_158 :
    m9t06_06bba_odBoxOk 5
      ⟨139, 143, 8, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bba_od5_159 :
    m9t06_06bba_odBoxOk 5
      ⟨143, 147, 8, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bba_od5_160 :
    m9t06_06bba_odBoxOk 5
      ⟨147, 151, 8, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bba_od5_161 :
    m9t06_06bba_odBoxOk 5
      ⟨151, 155, 8, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bba_od5_162 :
    m9t06_06bba_odBoxOk 5
      ⟨155, 159, 8, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bba_od5_163 :
    m9t06_06bba_odBoxOk 5
      ⟨159, 163, 8, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bba_od5_164 :
    m9t06_06bba_odBoxOk 5
      ⟨163, 167, 8, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bba_od5_165 :
    m9t06_06bba_odBoxOk 5
      ⟨167, 171, 8, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bba_od5_166 :
    m9t06_06bba_odBoxOk 5
      ⟨171, 175, 8, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bba_od5_167 :
    m9t06_06bba_odBoxOk 5
      ⟨175, 179, 8, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bba_od5_168 :
    m9t06_06bba_odBoxOk 5
      ⟨179, 183, 8, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bba_od5_169 :
    m9t06_06bba_odBoxOk 5
      ⟨183, 191, 8, 26, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bba_od5_170 :
    m9t06_06bba_odBoxOk 5
      ⟨191, 199, 8, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bba_od5_171 :
    m9t06_06bba_odBoxOk 5
      ⟨199, 207, 8, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bba_od5_172 :
    m9t06_06bba_odBoxOk 5
      ⟨207, 215, 8, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bba_od5_173 :
    m9t06_06bba_odBoxOk 5
      ⟨215, 223, 8, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bba_od5_174 :
    m9t06_06bba_odBoxOk 5
      ⟨223, 231, 8, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bba_od5_175 :
    m9t06_06bba_odBoxOk 5
      ⟨231, 239, 8, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bba_od5_176 :
    m9t06_06bba_odBoxOk 5
      ⟨239, 247, 8, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bba_od5_177 :
    m9t06_06bba_odBoxOk 5
      ⟨247, 255, 8, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bba_od5_178 :
    m9t06_06bba_odBoxOk 5
      ⟨255, 263, 8, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bba_od5_179 :
    m9t06_06bba_odBoxOk 5
      ⟨263, 271, 8, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bba_od5_180 :
    m9t06_06bba_odBoxOk 5
      ⟨271, 279, 8, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bba_od5_181 :
    m9t06_06bba_odBoxOk 5
      ⟨279, 287, 8, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bba_od5_182 :
    m9t06_06bba_odBoxOk 5
      ⟨287, 295, 8, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bba_od5_183 :
    m9t06_06bba_odBoxOk 5
      ⟨295, 311, 8, 12, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bba_od5_184 :
    m9t06_06bba_odBoxOk 5
      ⟨311, 327, 8, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bba_od5_185 :
    m9t06_06bba_odBoxOk 5
      ⟨327, 343, 8, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bba_od5_186 :
    m9t06_06bba_odBoxOk 5
      ⟨343, 359, 8, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bba_od5_187 :
    m9t06_06bba_odBoxOk 5
      ⟨718, 743, 16, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bba_od5_188 :
    m9t06_06bba_odBoxOk 5
      ⟨743, 768, 16, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_06bba_od5_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t06_06bba_pPos m9t06_06bba_pNeg m9t06_06bba_pPosCol m9t06_06bba_pNegCol
      2067 2068 5580 5581 4000 5
      48 1
      875 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t06_06bba_pPos m9t06_06bba_pNeg m9t06_06bba_pPosCol m9t06_06bba_pNegCol
      2067 2068 5580 5581 4000 5
      48 1
      6 1 (m9t06_06bba_od5_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bba_od5_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bba_od5_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bba_od5_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bba_od5_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bba_od5_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bba_od5_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bba_od5_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bba_od5_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bba_od5_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bba_od5_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bba_od5_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bba_od5_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bba_od5_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bba_od5_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bba_od5_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bba_od5_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bba_od5_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bba_od5_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bba_od5_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bba_od5_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bba_od5_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bba_od5_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bba_od5_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bba_od5_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bba_od5_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bba_od5_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bba_od5_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bba_od5_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bba_od5_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bba_od5_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bba_od5_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bba_od5_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bba_od5_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bba_od5_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bba_od5_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bba_od5_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bba_od5_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bba_od5_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bba_od5_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bba_od5_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bba_od5_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bba_od5_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bba_od5_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bba_od5_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bba_od5_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bba_od5_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bba_od5_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bba_od5_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bba_od5_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bba_od5_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bba_od5_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bba_od5_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bba_od5_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bba_od5_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bba_od5_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bba_od5_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bba_od5_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bba_od5_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bba_od5_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bba_od5_59 <|
  hr
private theorem m9t06_06bba_od5_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t06_06bba_pPos m9t06_06bba_pNeg m9t06_06bba_pPosCol m9t06_06bba_pNegCol
      2067 2068 5580 5581 4000 5
      48 1
      67 8 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t06_06bba_pPos m9t06_06bba_pNeg m9t06_06bba_pPosCol m9t06_06bba_pNegCol
      2067 2068 5580 5581 4000 5
      48 1
      875 128 (m9t06_06bba_od5_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bba_od5_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bba_od5_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bba_od5_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bba_od5_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bba_od5_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bba_od5_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bba_od5_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bba_od5_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bba_od5_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bba_od5_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bba_od5_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bba_od5_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bba_od5_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bba_od5_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bba_od5_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bba_od5_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bba_od5_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bba_od5_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bba_od5_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bba_od5_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bba_od5_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bba_od5_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bba_od5_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bba_od5_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bba_od5_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bba_od5_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bba_od5_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bba_od5_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bba_od5_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bba_od5_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bba_od5_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bba_od5_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bba_od5_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bba_od5_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bba_od5_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bba_od5_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bba_od5_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bba_od5_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bba_od5_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bba_od5_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bba_od5_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bba_od5_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bba_od5_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bba_od5_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bba_od5_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bba_od5_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bba_od5_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bba_od5_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bba_od5_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bba_od5_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bba_od5_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bba_od5_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bba_od5_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bba_od5_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bba_od5_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bba_od5_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bba_od5_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bba_od5_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bba_od5_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bba_od5_119 <|
  hr
private theorem m9t06_06bba_od5_ok_s2 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t06_06bba_pPos m9t06_06bba_pNeg m9t06_06bba_pPosCol m9t06_06bba_pNegCol
      2067 2068 5580 5581 4000 5
      48 1
      271 8 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t06_06bba_pPos m9t06_06bba_pNeg m9t06_06bba_pPosCol m9t06_06bba_pNegCol
      2067 2068 5580 5581 4000 5
      48 1
      67 8 (m9t06_06bba_od5_boxes_c2 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bba_od5_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bba_od5_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bba_od5_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bba_od5_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bba_od5_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bba_od5_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bba_od5_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bba_od5_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bba_od5_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bba_od5_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bba_od5_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bba_od5_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bba_od5_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bba_od5_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bba_od5_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bba_od5_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bba_od5_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bba_od5_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bba_od5_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bba_od5_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bba_od5_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bba_od5_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bba_od5_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bba_od5_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bba_od5_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bba_od5_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bba_od5_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bba_od5_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bba_od5_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bba_od5_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bba_od5_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bba_od5_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bba_od5_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bba_od5_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bba_od5_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bba_od5_155 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bba_od5_156 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bba_od5_157 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bba_od5_158 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bba_od5_159 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bba_od5_160 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bba_od5_161 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bba_od5_162 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bba_od5_163 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bba_od5_164 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bba_od5_165 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bba_od5_166 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bba_od5_167 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bba_od5_168 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bba_od5_169 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bba_od5_170 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bba_od5_171 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bba_od5_172 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bba_od5_173 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bba_od5_174 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bba_od5_175 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bba_od5_176 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bba_od5_177 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bba_od5_178 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bba_od5_179 <|
  hr
private theorem m9t06_06bba_od5_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t06_06bba_pPos m9t06_06bba_pNeg m9t06_06bba_pPosCol m9t06_06bba_pNegCol
      2067 2068 5580 5581 4000 5
      48 1
      271 8 m9t06_06bba_od5_boxes_c3 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bba_od5_180 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bba_od5_181 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bba_od5_182 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bba_od5_183 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bba_od5_184 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bba_od5_185 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bba_od5_186 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bba_od5_187 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06bba_od5_188 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m9t06_06bba_od5_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t06_06bba_pPos m9t06_06bba_pNeg m9t06_06bba_pPosCol m9t06_06bba_pNegCol
      2067 2068 5580 5581 4000 5
      48 1
      6 1 m9t06_06bba_od5_boxes = true :=
  m9t06_06bba_od5_ok_s0 <|
  m9t06_06bba_od5_ok_s1 <|
  m9t06_06bba_od5_ok_s2 <|
  m9t06_06bba_od5_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
