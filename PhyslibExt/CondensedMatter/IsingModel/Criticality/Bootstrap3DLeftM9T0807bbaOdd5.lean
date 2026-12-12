/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T0807bbaCore

/-!
# Mixed Odd Chunk 5 for `[0.51675,0.517]x[1.3995,1.39975]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [5..5]` for `m9t08_07bba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9t08_07bba_od5_0 :
    m9t08_07bba_odBoxOk 5
      ⟨96, 97, 16, 54, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od5_1 :
    m9t08_07bba_odBoxOk 5
      ⟨97, 98, 16, 54, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od5_2 :
    m9t08_07bba_odBoxOk 5
      ⟨196, 197, 32, 54, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od5_3 :
    m9t08_07bba_odBoxOk 5
      ⟨197, 198, 32, 54, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od5_4 :
    m9t08_07bba_odBoxOk 5
      ⟨198, 199, 32, 54, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od5_5 :
    m9t08_07bba_odBoxOk 5
      ⟨199, 200, 32, 54, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od5_6 :
    m9t08_07bba_odBoxOk 5
      ⟨200, 201, 32, 54, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od5_7 :
    m9t08_07bba_odBoxOk 5
      ⟨201, 202, 32, 54, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od5_8 :
    m9t08_07bba_odBoxOk 5
      ⟨202, 203, 32, 54, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od5_9 :
    m9t08_07bba_odBoxOk 5
      ⟨406, 407, 64, 54, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od5_10 :
    m9t08_07bba_odBoxOk 5
      ⟨407, 408, 64, 54, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od5_11 :
    m9t08_07bba_odBoxOk 5
      ⟨408, 409, 64, 54, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od5_12 :
    m9t08_07bba_odBoxOk 5
      ⟨409, 410, 64, 54, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od5_13 :
    m9t08_07bba_odBoxOk 5
      ⟨410, 411, 64, 54, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od5_14 :
    m9t08_07bba_odBoxOk 5
      ⟨411, 412, 64, 54, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od5_15 :
    m9t08_07bba_odBoxOk 5
      ⟨412, 413, 64, 54, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od5_16 :
    m9t08_07bba_odBoxOk 5
      ⟨413, 414, 64, 54, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od5_17 :
    m9t08_07bba_odBoxOk 5
      ⟨414, 415, 64, 54, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od5_18 :
    m9t08_07bba_odBoxOk 5
      ⟨415, 416, 64, 54, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od5_19 :
    m9t08_07bba_odBoxOk 5
      ⟨832, 833, 128, 54, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od5_20 :
    m9t08_07bba_odBoxOk 5
      ⟨833, 834, 128, 54, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od5_21 :
    m9t08_07bba_odBoxOk 5
      ⟨834, 835, 128, 54, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od5_22 :
    m9t08_07bba_odBoxOk 5
      ⟨835, 836, 128, 54, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od5_23 :
    m9t08_07bba_odBoxOk 5
      ⟨836, 837, 128, 54, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od5_24 :
    m9t08_07bba_odBoxOk 5
      ⟨837, 838, 128, 54, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od5_25 :
    m9t08_07bba_odBoxOk 5
      ⟨838, 839, 128, 54, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od5_26 :
    m9t08_07bba_odBoxOk 5
      ⟨839, 840, 128, 54, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od5_27 :
    m9t08_07bba_odBoxOk 5
      ⟨840, 841, 128, 54, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od5_28 :
    m9t08_07bba_odBoxOk 5
      ⟨841, 842, 128, 54, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od5_29 :
    m9t08_07bba_odBoxOk 5
      ⟨842, 843, 128, 54, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od5_30 :
    m9t08_07bba_odBoxOk 5
      ⟨843, 844, 128, 54, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od5_31 :
    m9t08_07bba_odBoxOk 5
      ⟨844, 845, 128, 54, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od5_32 :
    m9t08_07bba_odBoxOk 5
      ⟨845, 846, 128, 54, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od5_33 :
    m9t08_07bba_odBoxOk 5
      ⟨846, 847, 128, 54, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od5_34 :
    m9t08_07bba_odBoxOk 5
      ⟨847, 848, 128, 54, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od5_35 :
    m9t08_07bba_odBoxOk 5
      ⟨848, 849, 128, 54, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od5_36 :
    m9t08_07bba_odBoxOk 5
      ⟨849, 850, 128, 54, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od5_37 :
    m9t08_07bba_odBoxOk 5
      ⟨850, 851, 128, 54, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od5_38 :
    m9t08_07bba_odBoxOk 5
      ⟨851, 852, 128, 54, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od5_39 :
    m9t08_07bba_odBoxOk 5
      ⟨852, 853, 128, 54, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od5_40 :
    m9t08_07bba_odBoxOk 5
      ⟨853, 854, 128, 54, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od5_41 :
    m9t08_07bba_odBoxOk 5
      ⟨854, 855, 128, 54, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od5_42 :
    m9t08_07bba_odBoxOk 5
      ⟨855, 856, 128, 54, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od5_43 :
    m9t08_07bba_odBoxOk 5
      ⟨856, 857, 128, 54, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od5_44 :
    m9t08_07bba_odBoxOk 5
      ⟨857, 858, 128, 54, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od5_45 :
    m9t08_07bba_odBoxOk 5
      ⟨858, 859, 128, 54, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od5_46 :
    m9t08_07bba_odBoxOk 5
      ⟨859, 860, 128, 54, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od5_47 :
    m9t08_07bba_odBoxOk 5
      ⟨860, 861, 128, 54, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od5_48 :
    m9t08_07bba_odBoxOk 5
      ⟨861, 862, 128, 54, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od5_49 :
    m9t08_07bba_odBoxOk 5
      ⟨862, 863, 128, 54, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od5_50 :
    m9t08_07bba_odBoxOk 5
      ⟨863, 864, 128, 54, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od5_51 :
    m9t08_07bba_odBoxOk 5
      ⟨864, 865, 128, 54, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od5_52 :
    m9t08_07bba_odBoxOk 5
      ⟨865, 866, 128, 54, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od5_53 :
    m9t08_07bba_odBoxOk 5
      ⟨866, 867, 128, 54, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od5_54 :
    m9t08_07bba_odBoxOk 5
      ⟨867, 868, 128, 54, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od5_55 :
    m9t08_07bba_odBoxOk 5
      ⟨868, 869, 128, 54, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od5_56 :
    m9t08_07bba_odBoxOk 5
      ⟨869, 870, 128, 54, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od5_57 :
    m9t08_07bba_odBoxOk 5
      ⟨870, 871, 128, 54, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od5_58 :
    m9t08_07bba_odBoxOk 5
      ⟨871, 872, 128, 54, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od5_59 :
    m9t08_07bba_odBoxOk 5
      ⟨872, 873, 128, 54, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od5_60 :
    m9t08_07bba_odBoxOk 5
      ⟨873, 874, 128, 54, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od5_61 :
    m9t08_07bba_odBoxOk 5
      ⟨874, 875, 128, 54, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od5_62 :
    m9t08_07bba_odBoxOk 5
      ⟨875, 876, 128, 54, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od5_63 :
    m9t08_07bba_odBoxOk 5
      ⟨876, 877, 128, 54, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od5_64 :
    m9t08_07bba_odBoxOk 5
      ⟨877, 878, 128, 54, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od5_65 :
    m9t08_07bba_odBoxOk 5
      ⟨878, 879, 128, 54, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od5_66 :
    m9t08_07bba_odBoxOk 5
      ⟨879, 880, 128, 54, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od5_67 :
    m9t08_07bba_odBoxOk 5
      ⟨880, 881, 128, 54, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od5_68 :
    m9t08_07bba_odBoxOk 5
      ⟨881, 882, 128, 54, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od5_69 :
    m9t08_07bba_odBoxOk 5
      ⟨882, 883, 128, 54, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od5_70 :
    m9t08_07bba_odBoxOk 5
      ⟨883, 884, 128, 54, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od5_71 :
    m9t08_07bba_odBoxOk 5
      ⟨884, 885, 128, 54, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od5_72 :
    m9t08_07bba_odBoxOk 5
      ⟨885, 886, 128, 54, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od5_73 :
    m9t08_07bba_odBoxOk 5
      ⟨886, 887, 128, 54, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od5_74 :
    m9t08_07bba_odBoxOk 5
      ⟨887, 888, 128, 54, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od5_75 :
    m9t08_07bba_odBoxOk 5
      ⟨888, 889, 128, 54, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od5_76 :
    m9t08_07bba_odBoxOk 5
      ⟨889, 890, 128, 54, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od5_77 :
    m9t08_07bba_odBoxOk 5
      ⟨890, 891, 128, 54, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od5_78 :
    m9t08_07bba_odBoxOk 5
      ⟨891, 892, 128, 54, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od5_79 :
    m9t08_07bba_odBoxOk 5
      ⟨892, 893, 128, 54, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od5_80 :
    m9t08_07bba_odBoxOk 5
      ⟨893, 894, 128, 54, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od5_81 :
    m9t08_07bba_odBoxOk 5
      ⟨894, 895, 128, 54, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od5_82 :
    m9t08_07bba_odBoxOk 5
      ⟨895, 896, 128, 54, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od5_83 :
    m9t08_07bba_odBoxOk 5
      ⟨896, 897, 128, 53, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od5_84 :
    m9t08_07bba_odBoxOk 5
      ⟨897, 898, 128, 53, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od5_85 :
    m9t08_07bba_odBoxOk 5
      ⟨898, 899, 128, 53, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od5_86 :
    m9t08_07bba_odBoxOk 5
      ⟨899, 900, 128, 53, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od5_87 :
    m9t08_07bba_odBoxOk 5
      ⟨900, 901, 128, 53, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od5_88 :
    m9t08_07bba_odBoxOk 5
      ⟨901, 902, 128, 53, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od5_89 :
    m9t08_07bba_odBoxOk 5
      ⟨902, 903, 128, 53, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od5_90 :
    m9t08_07bba_odBoxOk 5
      ⟨903, 904, 128, 53, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od5_91 :
    m9t08_07bba_odBoxOk 5
      ⟨904, 905, 128, 53, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od5_92 :
    m9t08_07bba_odBoxOk 5
      ⟨905, 906, 128, 53, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od5_93 :
    m9t08_07bba_odBoxOk 5
      ⟨906, 907, 128, 53, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od5_94 :
    m9t08_07bba_odBoxOk 5
      ⟨907, 908, 128, 53, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od5_95 :
    m9t08_07bba_odBoxOk 5
      ⟨908, 909, 128, 53, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od5_96 :
    m9t08_07bba_odBoxOk 5
      ⟨909, 910, 128, 53, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od5_97 :
    m9t08_07bba_odBoxOk 5
      ⟨910, 911, 128, 53, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od5_98 :
    m9t08_07bba_odBoxOk 5
      ⟨911, 912, 128, 53, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od5_99 :
    m9t08_07bba_odBoxOk 5
      ⟨456, 457, 64, 53, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od5_100 :
    m9t08_07bba_odBoxOk 5
      ⟨457, 458, 64, 53, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od5_101 :
    m9t08_07bba_odBoxOk 5
      ⟨458, 459, 64, 53, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od5_102 :
    m9t08_07bba_odBoxOk 5
      ⟨459, 460, 64, 53, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od5_103 :
    m9t08_07bba_odBoxOk 5
      ⟨460, 461, 64, 53, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od5_104 :
    m9t08_07bba_odBoxOk 5
      ⟨461, 462, 64, 53, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od5_105 :
    m9t08_07bba_odBoxOk 5
      ⟨462, 463, 64, 53, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od5_106 :
    m9t08_07bba_odBoxOk 5
      ⟨463, 464, 64, 53, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od5_107 :
    m9t08_07bba_odBoxOk 5
      ⟨464, 465, 64, 53, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od5_108 :
    m9t08_07bba_odBoxOk 5
      ⟨465, 466, 64, 53, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od5_109 :
    m9t08_07bba_odBoxOk 5
      ⟨466, 467, 64, 53, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od5_110 :
    m9t08_07bba_odBoxOk 5
      ⟨467, 468, 64, 53, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od5_111 :
    m9t08_07bba_odBoxOk 5
      ⟨468, 469, 64, 53, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od5_112 :
    m9t08_07bba_odBoxOk 5
      ⟨469, 470, 64, 53, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od5_113 :
    m9t08_07bba_odBoxOk 5
      ⟨470, 471, 64, 53, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od5_114 :
    m9t08_07bba_odBoxOk 5
      ⟨471, 473, 64, 53, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od5_115 :
    m9t08_07bba_odBoxOk 5
      ⟨473, 475, 64, 53, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od5_116 :
    m9t08_07bba_odBoxOk 5
      ⟨475, 477, 64, 53, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od5_117 :
    m9t08_07bba_odBoxOk 5
      ⟨477, 479, 64, 53, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od5_118 :
    m9t08_07bba_odBoxOk 5
      ⟨479, 481, 64, 53, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od5_119 :
    m9t08_07bba_odBoxOk 5
      ⟨481, 483, 64, 53, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od5_120 :
    m9t08_07bba_odBoxOk 5
      ⟨483, 485, 64, 53, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od5_121 :
    m9t08_07bba_odBoxOk 5
      ⟨485, 487, 64, 53, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od5_122 :
    m9t08_07bba_odBoxOk 5
      ⟨487, 489, 64, 53, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od5_123 :
    m9t08_07bba_odBoxOk 5
      ⟨489, 491, 64, 53, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od5_124 :
    m9t08_07bba_odBoxOk 5
      ⟨491, 493, 64, 53, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od5_125 :
    m9t08_07bba_odBoxOk 5
      ⟨493, 495, 64, 53, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od5_126 :
    m9t08_07bba_odBoxOk 5
      ⟨495, 497, 64, 53, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od5_127 :
    m9t08_07bba_odBoxOk 5
      ⟨497, 499, 64, 53, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od5_128 :
    m9t08_07bba_odBoxOk 5
      ⟨499, 503, 64, 53, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od5_129 :
    m9t08_07bba_odBoxOk 5
      ⟨503, 507, 64, 53, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od5_130 :
    m9t08_07bba_odBoxOk 5
      ⟨507, 511, 64, 53, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od5_131 :
    m9t08_07bba_odBoxOk 5
      ⟨511, 515, 64, 53, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od5_132 :
    m9t08_07bba_odBoxOk 5
      ⟨515, 519, 64, 52, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od5_133 :
    m9t08_07bba_odBoxOk 5
      ⟨519, 523, 64, 52, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od5_134 :
    m9t08_07bba_odBoxOk 5
      ⟨523, 527, 64, 52, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od5_135 :
    m9t08_07bba_odBoxOk 5
      ⟨527, 531, 64, 52, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od5_136 :
    m9t08_07bba_odBoxOk 5
      ⟨531, 535, 64, 52, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od5_137 :
    m9t08_07bba_odBoxOk 5
      ⟨535, 539, 64, 52, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od5_138 :
    m9t08_07bba_odBoxOk 5
      ⟨539, 543, 64, 52, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od5_139 :
    m9t08_07bba_odBoxOk 5
      ⟨543, 547, 64, 52, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od5_140 :
    m9t08_07bba_odBoxOk 5
      ⟨547, 551, 64, 52, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od5_141 :
    m9t08_07bba_odBoxOk 5
      ⟨551, 555, 64, 52, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od5_142 :
    m9t08_07bba_odBoxOk 5
      ⟨555, 559, 64, 52, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od5_143 :
    m9t08_07bba_odBoxOk 5
      ⟨559, 567, 64, 52, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od5_144 :
    m9t08_07bba_odBoxOk 5
      ⟨567, 575, 64, 52, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od5_145 :
    m9t08_07bba_odBoxOk 5
      ⟨575, 583, 64, 52, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od5_146 :
    m9t08_07bba_odBoxOk 5
      ⟨583, 591, 64, 51, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od5_147 :
    m9t08_07bba_odBoxOk 5
      ⟨591, 599, 64, 51, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od5_148 :
    m9t08_07bba_odBoxOk 5
      ⟨599, 607, 64, 51, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od5_149 :
    m9t08_07bba_odBoxOk 5
      ⟨607, 615, 64, 51, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od5_150 :
    m9t08_07bba_odBoxOk 5
      ⟨615, 623, 64, 51, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od5_151 :
    m9t08_07bba_odBoxOk 5
      ⟨623, 631, 64, 51, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od5_152 :
    m9t08_07bba_odBoxOk 5
      ⟨631, 639, 64, 51, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od5_153 :
    m9t08_07bba_odBoxOk 5
      ⟨639, 647, 64, 51, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od5_154 :
    m9t08_07bba_odBoxOk 5
      ⟨647, 655, 64, 50, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od5_155 :
    m9t08_07bba_odBoxOk 5
      ⟨655, 663, 64, 50, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od5_156 :
    m9t08_07bba_odBoxOk 5
      ⟨663, 671, 64, 50, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od5_157 :
    m9t08_07bba_odBoxOk 5
      ⟨671, 679, 64, 50, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od5_158 :
    m9t08_07bba_odBoxOk 5
      ⟨679, 687, 64, 50, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od5_159 :
    m9t08_07bba_odBoxOk 5
      ⟨687, 695, 64, 50, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od5_160 :
    m9t08_07bba_odBoxOk 5
      ⟨695, 703, 64, 50, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od5_161 :
    m9t08_07bba_odBoxOk 5
      ⟨703, 711, 64, 50, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od5_162 :
    m9t08_07bba_odBoxOk 5
      ⟨711, 719, 64, 49, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od5_163 :
    m9t08_07bba_odBoxOk 5
      ⟨719, 727, 64, 49, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od5_164 :
    m9t08_07bba_odBoxOk 5
      ⟨727, 735, 64, 49, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od5_165 :
    m9t08_07bba_odBoxOk 5
      ⟨735, 743, 64, 49, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od5_166 :
    m9t08_07bba_odBoxOk 5
      ⟨743, 759, 64, 49, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od5_167 :
    m9t08_07bba_odBoxOk 5
      ⟨759, 775, 64, 49, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od5_168 :
    m9t08_07bba_odBoxOk 5
      ⟨775, 791, 64, 48, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od5_169 :
    m9t08_07bba_odBoxOk 5
      ⟨791, 807, 64, 48, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od5_170 :
    m9t08_07bba_odBoxOk 5
      ⟨807, 823, 64, 48, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od5_171 :
    m9t08_07bba_odBoxOk 5
      ⟨823, 839, 64, 48, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od5_172 :
    m9t08_07bba_odBoxOk 5
      ⟨839, 855, 64, 47, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od5_173 :
    m9t08_07bba_odBoxOk 5
      ⟨855, 871, 64, 47, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od5_174 :
    m9t08_07bba_odBoxOk 5
      ⟨871, 887, 64, 47, 9, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od5_175 :
    m9t08_07bba_odBoxOk 5
      ⟨887, 903, 64, 47, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od5_176 :
    m9t08_07bba_odBoxOk 5
      ⟨903, 919, 64, 46, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od5_177 :
    m9t08_07bba_odBoxOk 5
      ⟨919, 935, 64, 46, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od5_178 :
    m9t08_07bba_odBoxOk 5
      ⟨935, 951, 64, 46, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od5_179 :
    m9t08_07bba_odBoxOk 5
      ⟨951, 967, 64, 46, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od5_180 :
    m9t08_07bba_odBoxOk 5
      ⟨967, 983, 64, 45, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od5_181 :
    m9t08_07bba_odBoxOk 5
      ⟨983, 999, 64, 45, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od5_182 :
    m9t08_07bba_odBoxOk 5
      ⟨999, 1015, 64, 45, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od5_183 :
    m9t08_07bba_odBoxOk 5
      ⟨1015, 1031, 64, 45, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od5_184 :
    m9t08_07bba_odBoxOk 5
      ⟨1031, 1047, 64, 44, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od5_185 :
    m9t08_07bba_odBoxOk 5
      ⟨1047, 1063, 64, 44, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od5_186 :
    m9t08_07bba_odBoxOk 5
      ⟨1063, 1095, 64, 44, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od5_187 :
    m9t08_07bba_odBoxOk 5
      ⟨1095, 1127, 64, 43, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od5_188 :
    m9t08_07bba_odBoxOk 5
      ⟨1127, 1159, 64, 43, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od5_189 :
    m9t08_07bba_odBoxOk 5
      ⟨1159, 1191, 64, 42, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od5_190 :
    m9t08_07bba_odBoxOk 5
      ⟨1191, 1223, 64, 42, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od5_191 :
    m9t08_07bba_odBoxOk 5
      ⟨1223, 1255, 64, 41, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od5_192 :
    m9t08_07bba_odBoxOk 5
      ⟨1255, 1287, 64, 41, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od5_193 :
    m9t08_07bba_odBoxOk 5
      ⟨1287, 1319, 64, 40, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od5_194 :
    m9t08_07bba_odBoxOk 5
      ⟨1319, 1351, 64, 40, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od5_195 :
    m9t08_07bba_odBoxOk 5
      ⟨1351, 1383, 64, 39, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od5_196 :
    m9t08_07bba_odBoxOk 5
      ⟨1383, 1415, 64, 39, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od5_197 :
    m9t08_07bba_odBoxOk 5
      ⟨1415, 1447, 64, 38, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od5_198 :
    m9t08_07bba_odBoxOk 5
      ⟨1447, 1479, 64, 38, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od5_199 :
    m9t08_07bba_odBoxOk 5
      ⟨1479, 1511, 64, 37, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od5_200 :
    m9t08_07bba_odBoxOk 5
      ⟨1511, 1543, 64, 37, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od5_201 :
    m9t08_07bba_odBoxOk 5
      ⟨1543, 1607, 64, 36, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od5_202 :
    m9t08_07bba_odBoxOk 5
      ⟨1607, 1671, 64, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od5_203 :
    m9t08_07bba_odBoxOk 5
      ⟨1671, 1735, 64, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od5_204 :
    m9t08_07bba_odBoxOk 5
      ⟨1735, 1799, 64, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od5_205 :
    m9t08_07bba_odBoxOk 5
      ⟨1799, 1863, 64, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od5_206 :
    m9t08_07bba_odBoxOk 5
      ⟨1863, 1927, 64, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od5_207 :
    m9t08_07bba_odBoxOk 5
      ⟨1927, 1991, 64, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od5_208 :
    m9t08_07bba_odBoxOk 5
      ⟨1991, 2055, 64, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od5_209 :
    m9t08_07bba_odBoxOk 5
      ⟨2055, 2119, 64, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od5_210 :
    m9t08_07bba_odBoxOk 5
      ⟨2119, 2183, 64, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od5_211 :
    m9t08_07bba_odBoxOk 5
      ⟨2183, 2247, 64, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od5_212 :
    m9t08_07bba_odBoxOk 5
      ⟨2247, 2311, 64, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od5_213 :
    m9t08_07bba_odBoxOk 5
      ⟨2311, 2375, 64, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od5_214 :
    m9t08_07bba_odBoxOk 5
      ⟨2375, 2503, 64, 23, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od5_215 :
    m9t08_07bba_odBoxOk 5
      ⟨2503, 2631, 64, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od5_216 :
    m9t08_07bba_odBoxOk 5
      ⟨2631, 2759, 64, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od5_217 :
    m9t08_07bba_odBoxOk 5
      ⟨2759, 2887, 64, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od5_218 :
    m9t08_07bba_odBoxOk 5
      ⟨2887, 3015, 64, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od5_219 :
    m9t08_07bba_odBoxOk 5
      ⟨3015, 3143, 64, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od5_220 :
    m9t08_07bba_odBoxOk 5
      ⟨3143, 3271, 64, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od5_221 :
    m9t08_07bba_odBoxOk 5
      ⟨3271, 3399, 64, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od5_222 :
    m9t08_07bba_odBoxOk 5
      ⟨3399, 3527, 64, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od5_223 :
    m9t08_07bba_odBoxOk 5
      ⟨3527, 3655, 64, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od5_224 :
    m9t08_07bba_odBoxOk 5
      ⟨3655, 3840, 64, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od5_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_07bba_pPos m9t08_07bba_pNeg m9t08_07bba_pPosCol m9t08_07bba_pNegCol
      2067 2068 5598 5599 4000 5
      60 1
      873 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_07bba_pPos m9t08_07bba_pNeg m9t08_07bba_pPosCol m9t08_07bba_pNegCol
      2067 2068 5598 5599 4000 5
      60 1
      6 1 (m9t08_07bba_od5_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od5_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od5_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od5_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od5_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od5_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od5_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od5_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od5_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od5_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od5_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od5_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od5_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od5_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od5_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od5_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od5_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od5_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od5_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od5_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od5_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od5_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od5_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od5_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od5_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od5_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od5_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od5_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od5_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od5_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od5_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od5_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od5_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od5_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od5_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od5_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od5_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od5_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od5_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od5_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od5_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od5_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od5_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od5_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od5_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od5_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od5_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od5_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od5_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od5_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od5_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od5_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od5_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od5_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od5_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od5_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od5_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od5_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od5_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od5_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od5_59 <|
  hr
private theorem m9t08_07bba_od5_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_07bba_pPos m9t08_07bba_pNeg m9t08_07bba_pPosCol m9t08_07bba_pNegCol
      2067 2068 5598 5599 4000 5
      60 1
      483 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_07bba_pPos m9t08_07bba_pNeg m9t08_07bba_pPosCol m9t08_07bba_pNegCol
      2067 2068 5598 5599 4000 5
      60 1
      873 128 (m9t08_07bba_od5_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od5_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od5_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od5_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od5_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od5_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od5_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od5_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od5_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od5_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od5_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od5_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od5_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od5_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od5_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od5_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od5_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od5_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od5_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od5_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od5_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od5_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od5_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od5_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od5_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od5_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od5_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od5_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od5_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od5_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od5_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od5_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od5_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od5_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od5_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od5_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od5_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od5_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od5_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od5_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od5_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od5_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od5_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od5_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od5_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od5_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od5_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od5_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od5_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od5_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od5_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od5_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od5_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od5_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od5_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od5_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od5_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od5_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od5_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od5_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od5_119 <|
  hr
private theorem m9t08_07bba_od5_ok_s2 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_07bba_pPos m9t08_07bba_pNeg m9t08_07bba_pPosCol m9t08_07bba_pNegCol
      2067 2068 5598 5599 4000 5
      60 1
      967 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_07bba_pPos m9t08_07bba_pNeg m9t08_07bba_pPosCol m9t08_07bba_pNegCol
      2067 2068 5598 5599 4000 5
      60 1
      483 64 (m9t08_07bba_od5_boxes_c2 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od5_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od5_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od5_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od5_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od5_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od5_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od5_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od5_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od5_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od5_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od5_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od5_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od5_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od5_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od5_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od5_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od5_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od5_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od5_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od5_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od5_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od5_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od5_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od5_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od5_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od5_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od5_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od5_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od5_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od5_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od5_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od5_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od5_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od5_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od5_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od5_155 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od5_156 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od5_157 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od5_158 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od5_159 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od5_160 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od5_161 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od5_162 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od5_163 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od5_164 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od5_165 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od5_166 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od5_167 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od5_168 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od5_169 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od5_170 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od5_171 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od5_172 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od5_173 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od5_174 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od5_175 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od5_176 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od5_177 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od5_178 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od5_179 <|
  hr
private theorem m9t08_07bba_od5_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_07bba_pPos m9t08_07bba_pNeg m9t08_07bba_pPosCol m9t08_07bba_pNegCol
      2067 2068 5598 5599 4000 5
      60 1
      967 64 m9t08_07bba_od5_boxes_c3 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od5_180 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od5_181 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od5_182 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od5_183 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od5_184 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od5_185 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od5_186 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od5_187 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od5_188 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od5_189 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od5_190 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od5_191 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od5_192 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od5_193 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od5_194 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od5_195 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od5_196 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od5_197 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od5_198 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od5_199 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od5_200 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od5_201 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od5_202 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od5_203 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od5_204 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od5_205 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od5_206 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od5_207 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od5_208 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od5_209 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od5_210 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od5_211 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od5_212 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od5_213 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od5_214 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od5_215 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od5_216 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od5_217 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od5_218 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od5_219 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od5_220 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od5_221 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od5_222 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od5_223 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od5_224 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m9t08_07bba_od5_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_07bba_pPos m9t08_07bba_pNeg m9t08_07bba_pPosCol m9t08_07bba_pNegCol
      2067 2068 5598 5599 4000 5
      60 1
      6 1 m9t08_07bba_od5_boxes = true :=
  m9t08_07bba_od5_ok_s0 <|
  m9t08_07bba_od5_ok_s1 <|
  m9t08_07bba_od5_ok_s2 <|
  m9t08_07bba_od5_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
