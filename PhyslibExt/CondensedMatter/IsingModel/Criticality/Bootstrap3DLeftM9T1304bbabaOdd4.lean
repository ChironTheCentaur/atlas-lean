/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T1304bbabaCore

/-!
# Mixed Odd Chunk 4 for `[0.516875,0.517]x[1.408,1.408125]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [4..4]` for `m9t13_04bbaba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9t13_04bbaba_od4_0 :
    m9t13_04bbaba_odBoxOk 4
      ⟨40, 41, 8, 43, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m9t13_04bbaba_od4_1 :
    m9t13_04bbaba_odBoxOk 4
      ⟨82, 83, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9t13_04bbaba_od4_2 :
    m9t13_04bbaba_odBoxOk 4
      ⟨83, 84, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9t13_04bbaba_od4_3 :
    m9t13_04bbaba_odBoxOk 4
      ⟨84, 85, 16, 43, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9t13_04bbaba_od4_4 :
    m9t13_04bbaba_odBoxOk 4
      ⟨85, 86, 16, 43, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9t13_04bbaba_od4_5 :
    m9t13_04bbaba_odBoxOk 4
      ⟨86, 87, 16, 43, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m9t13_04bbaba_od4_6 :
    m9t13_04bbaba_odBoxOk 4
      ⟨87, 88, 16, 43, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m9t13_04bbaba_od4_7 :
    m9t13_04bbaba_odBoxOk 4
      ⟨176, 177, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbaba_od4_8 :
    m9t13_04bbaba_odBoxOk 4
      ⟨177, 178, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbaba_od4_9 :
    m9t13_04bbaba_odBoxOk 4
      ⟨178, 179, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbaba_od4_10 :
    m9t13_04bbaba_odBoxOk 4
      ⟨179, 180, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbaba_od4_11 :
    m9t13_04bbaba_odBoxOk 4
      ⟨180, 181, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbaba_od4_12 :
    m9t13_04bbaba_odBoxOk 4
      ⟨181, 182, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbaba_od4_13 :
    m9t13_04bbaba_odBoxOk 4
      ⟨182, 183, 32, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbaba_od4_14 :
    m9t13_04bbaba_odBoxOk 4
      ⟨183, 184, 32, 43, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbaba_od4_15 :
    m9t13_04bbaba_odBoxOk 4
      ⟨368, 369, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbaba_od4_16 :
    m9t13_04bbaba_odBoxOk 4
      ⟨369, 370, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbaba_od4_17 :
    m9t13_04bbaba_odBoxOk 4
      ⟨370, 371, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbaba_od4_18 :
    m9t13_04bbaba_odBoxOk 4
      ⟨371, 372, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbaba_od4_19 :
    m9t13_04bbaba_odBoxOk 4
      ⟨372, 373, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbaba_od4_20 :
    m9t13_04bbaba_odBoxOk 4
      ⟨373, 374, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbaba_od4_21 :
    m9t13_04bbaba_odBoxOk 4
      ⟨374, 375, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbaba_od4_22 :
    m9t13_04bbaba_odBoxOk 4
      ⟨375, 376, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbaba_od4_23 :
    m9t13_04bbaba_odBoxOk 4
      ⟨376, 377, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbaba_od4_24 :
    m9t13_04bbaba_odBoxOk 4
      ⟨377, 378, 64, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbaba_od4_25 :
    m9t13_04bbaba_odBoxOk 4
      ⟨378, 379, 64, 43, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbaba_od4_26 :
    m9t13_04bbaba_odBoxOk 4
      ⟨758, 759, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbaba_od4_27 :
    m9t13_04bbaba_odBoxOk 4
      ⟨759, 760, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbaba_od4_28 :
    m9t13_04bbaba_odBoxOk 4
      ⟨760, 761, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbaba_od4_29 :
    m9t13_04bbaba_odBoxOk 4
      ⟨761, 762, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbaba_od4_30 :
    m9t13_04bbaba_odBoxOk 4
      ⟨762, 763, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbaba_od4_31 :
    m9t13_04bbaba_odBoxOk 4
      ⟨763, 764, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbaba_od4_32 :
    m9t13_04bbaba_odBoxOk 4
      ⟨764, 765, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbaba_od4_33 :
    m9t13_04bbaba_odBoxOk 4
      ⟨765, 766, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbaba_od4_34 :
    m9t13_04bbaba_odBoxOk 4
      ⟨766, 767, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbaba_od4_35 :
    m9t13_04bbaba_odBoxOk 4
      ⟨767, 768, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbaba_od4_36 :
    m9t13_04bbaba_odBoxOk 4
      ⟨768, 769, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbaba_od4_37 :
    m9t13_04bbaba_odBoxOk 4
      ⟨769, 770, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbaba_od4_38 :
    m9t13_04bbaba_odBoxOk 4
      ⟨770, 771, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbaba_od4_39 :
    m9t13_04bbaba_odBoxOk 4
      ⟨771, 772, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbaba_od4_40 :
    m9t13_04bbaba_odBoxOk 4
      ⟨772, 773, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbaba_od4_41 :
    m9t13_04bbaba_odBoxOk 4
      ⟨773, 774, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbaba_od4_42 :
    m9t13_04bbaba_odBoxOk 4
      ⟨774, 775, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbaba_od4_43 :
    m9t13_04bbaba_odBoxOk 4
      ⟨775, 776, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbaba_od4_44 :
    m9t13_04bbaba_odBoxOk 4
      ⟨776, 777, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbaba_od4_45 :
    m9t13_04bbaba_odBoxOk 4
      ⟨777, 778, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbaba_od4_46 :
    m9t13_04bbaba_odBoxOk 4
      ⟨778, 779, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbaba_od4_47 :
    m9t13_04bbaba_odBoxOk 4
      ⟨779, 780, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbaba_od4_48 :
    m9t13_04bbaba_odBoxOk 4
      ⟨780, 781, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbaba_od4_49 :
    m9t13_04bbaba_odBoxOk 4
      ⟨781, 782, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbaba_od4_50 :
    m9t13_04bbaba_odBoxOk 4
      ⟨782, 783, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbaba_od4_51 :
    m9t13_04bbaba_odBoxOk 4
      ⟨783, 784, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbaba_od4_52 :
    m9t13_04bbaba_odBoxOk 4
      ⟨784, 785, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbaba_od4_53 :
    m9t13_04bbaba_odBoxOk 4
      ⟨785, 786, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbaba_od4_54 :
    m9t13_04bbaba_odBoxOk 4
      ⟨786, 787, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbaba_od4_55 :
    m9t13_04bbaba_odBoxOk 4
      ⟨787, 788, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbaba_od4_56 :
    m9t13_04bbaba_odBoxOk 4
      ⟨788, 789, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbaba_od4_57 :
    m9t13_04bbaba_odBoxOk 4
      ⟨789, 790, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbaba_od4_58 :
    m9t13_04bbaba_odBoxOk 4
      ⟨790, 791, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbaba_od4_59 :
    m9t13_04bbaba_odBoxOk 4
      ⟨791, 793, 128, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbaba_od4_60 :
    m9t13_04bbaba_odBoxOk 4
      ⟨793, 795, 128, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbaba_od4_61 :
    m9t13_04bbaba_odBoxOk 4
      ⟨795, 797, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbaba_od4_62 :
    m9t13_04bbaba_odBoxOk 4
      ⟨797, 799, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbaba_od4_63 :
    m9t13_04bbaba_odBoxOk 4
      ⟨799, 801, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbaba_od4_64 :
    m9t13_04bbaba_odBoxOk 4
      ⟨801, 803, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbaba_od4_65 :
    m9t13_04bbaba_odBoxOk 4
      ⟨803, 805, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbaba_od4_66 :
    m9t13_04bbaba_odBoxOk 4
      ⟨805, 807, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbaba_od4_67 :
    m9t13_04bbaba_odBoxOk 4
      ⟨807, 809, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbaba_od4_68 :
    m9t13_04bbaba_odBoxOk 4
      ⟨809, 811, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbaba_od4_69 :
    m9t13_04bbaba_odBoxOk 4
      ⟨811, 813, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbaba_od4_70 :
    m9t13_04bbaba_odBoxOk 4
      ⟨813, 815, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbaba_od4_71 :
    m9t13_04bbaba_odBoxOk 4
      ⟨815, 817, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbaba_od4_72 :
    m9t13_04bbaba_odBoxOk 4
      ⟨817, 819, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbaba_od4_73 :
    m9t13_04bbaba_odBoxOk 4
      ⟨819, 821, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbaba_od4_74 :
    m9t13_04bbaba_odBoxOk 4
      ⟨821, 823, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbaba_od4_75 :
    m9t13_04bbaba_odBoxOk 4
      ⟨823, 825, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbaba_od4_76 :
    m9t13_04bbaba_odBoxOk 4
      ⟨825, 827, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbaba_od4_77 :
    m9t13_04bbaba_odBoxOk 4
      ⟨827, 829, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbaba_od4_78 :
    m9t13_04bbaba_odBoxOk 4
      ⟨829, 831, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbaba_od4_79 :
    m9t13_04bbaba_odBoxOk 4
      ⟨831, 833, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbaba_od4_80 :
    m9t13_04bbaba_odBoxOk 4
      ⟨833, 835, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbaba_od4_81 :
    m9t13_04bbaba_odBoxOk 4
      ⟨835, 837, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbaba_od4_82 :
    m9t13_04bbaba_odBoxOk 4
      ⟨837, 839, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbaba_od4_83 :
    m9t13_04bbaba_odBoxOk 4
      ⟨839, 841, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbaba_od4_84 :
    m9t13_04bbaba_odBoxOk 4
      ⟨841, 843, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbaba_od4_85 :
    m9t13_04bbaba_odBoxOk 4
      ⟨843, 845, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbaba_od4_86 :
    m9t13_04bbaba_odBoxOk 4
      ⟨845, 847, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbaba_od4_87 :
    m9t13_04bbaba_odBoxOk 4
      ⟨847, 849, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbaba_od4_88 :
    m9t13_04bbaba_odBoxOk 4
      ⟨849, 851, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbaba_od4_89 :
    m9t13_04bbaba_odBoxOk 4
      ⟨851, 853, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbaba_od4_90 :
    m9t13_04bbaba_odBoxOk 4
      ⟨853, 855, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbaba_od4_91 :
    m9t13_04bbaba_odBoxOk 4
      ⟨855, 857, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbaba_od4_92 :
    m9t13_04bbaba_odBoxOk 4
      ⟨857, 859, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbaba_od4_93 :
    m9t13_04bbaba_odBoxOk 4
      ⟨859, 861, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbaba_od4_94 :
    m9t13_04bbaba_odBoxOk 4
      ⟨861, 863, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbaba_od4_95 :
    m9t13_04bbaba_odBoxOk 4
      ⟨863, 867, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbaba_od4_96 :
    m9t13_04bbaba_odBoxOk 4
      ⟨867, 871, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbaba_od4_97 :
    m9t13_04bbaba_odBoxOk 4
      ⟨871, 875, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbaba_od4_98 :
    m9t13_04bbaba_odBoxOk 4
      ⟨875, 879, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbaba_od4_99 :
    m9t13_04bbaba_odBoxOk 4
      ⟨879, 883, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbaba_od4_100 :
    m9t13_04bbaba_odBoxOk 4
      ⟨883, 887, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbaba_od4_101 :
    m9t13_04bbaba_odBoxOk 4
      ⟨887, 891, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbaba_od4_102 :
    m9t13_04bbaba_odBoxOk 4
      ⟨891, 895, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbaba_od4_103 :
    m9t13_04bbaba_odBoxOk 4
      ⟨895, 899, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbaba_od4_104 :
    m9t13_04bbaba_odBoxOk 4
      ⟨899, 903, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbaba_od4_105 :
    m9t13_04bbaba_odBoxOk 4
      ⟨903, 907, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbaba_od4_106 :
    m9t13_04bbaba_odBoxOk 4
      ⟨907, 911, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbaba_od4_107 :
    m9t13_04bbaba_odBoxOk 4
      ⟨911, 915, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbaba_od4_108 :
    m9t13_04bbaba_odBoxOk 4
      ⟨915, 919, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbaba_od4_109 :
    m9t13_04bbaba_odBoxOk 4
      ⟨919, 923, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbaba_od4_110 :
    m9t13_04bbaba_odBoxOk 4
      ⟨923, 927, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbaba_od4_111 :
    m9t13_04bbaba_odBoxOk 4
      ⟨927, 935, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbaba_od4_112 :
    m9t13_04bbaba_odBoxOk 4
      ⟨935, 943, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbaba_od4_113 :
    m9t13_04bbaba_odBoxOk 4
      ⟨943, 951, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbaba_od4_114 :
    m9t13_04bbaba_odBoxOk 4
      ⟨951, 959, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbaba_od4_115 :
    m9t13_04bbaba_odBoxOk 4
      ⟨959, 967, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbaba_od4_116 :
    m9t13_04bbaba_odBoxOk 4
      ⟨967, 975, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbaba_od4_117 :
    m9t13_04bbaba_odBoxOk 4
      ⟨975, 983, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbaba_od4_118 :
    m9t13_04bbaba_odBoxOk 4
      ⟨983, 991, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbaba_od4_119 :
    m9t13_04bbaba_odBoxOk 4
      ⟨991, 999, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbaba_od4_120 :
    m9t13_04bbaba_odBoxOk 4
      ⟨999, 1007, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbaba_od4_121 :
    m9t13_04bbaba_odBoxOk 4
      ⟨1007, 1015, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbaba_od4_122 :
    m9t13_04bbaba_odBoxOk 4
      ⟨1015, 1023, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbaba_od4_123 :
    m9t13_04bbaba_odBoxOk 4
      ⟨1023, 1031, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbaba_od4_124 :
    m9t13_04bbaba_odBoxOk 4
      ⟨1031, 1039, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbaba_od4_125 :
    m9t13_04bbaba_odBoxOk 4
      ⟨1039, 1055, 128, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbaba_od4_126 :
    m9t13_04bbaba_odBoxOk 4
      ⟨1055, 1071, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbaba_od4_127 :
    m9t13_04bbaba_odBoxOk 4
      ⟨1071, 1087, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbaba_od4_128 :
    m9t13_04bbaba_odBoxOk 4
      ⟨1087, 1103, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbaba_od4_129 :
    m9t13_04bbaba_odBoxOk 4
      ⟨1103, 1119, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbaba_od4_130 :
    m9t13_04bbaba_odBoxOk 4
      ⟨1119, 1135, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbaba_od4_131 :
    m9t13_04bbaba_odBoxOk 4
      ⟨1135, 1151, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbaba_od4_132 :
    m9t13_04bbaba_odBoxOk 4
      ⟨1151, 1167, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbaba_od4_133 :
    m9t13_04bbaba_odBoxOk 4
      ⟨1167, 1183, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbaba_od4_134 :
    m9t13_04bbaba_odBoxOk 4
      ⟨1183, 1199, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbaba_od4_135 :
    m9t13_04bbaba_odBoxOk 4
      ⟨1199, 1215, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbaba_od4_136 :
    m9t13_04bbaba_odBoxOk 4
      ⟨1215, 1231, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbaba_od4_137 :
    m9t13_04bbaba_odBoxOk 4
      ⟨1231, 1247, 128, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbaba_od4_138 :
    m9t13_04bbaba_odBoxOk 4
      ⟨1247, 1279, 128, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbaba_od4_139 :
    m9t13_04bbaba_odBoxOk 4
      ⟨1279, 1311, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbaba_od4_140 :
    m9t13_04bbaba_odBoxOk 4
      ⟨1311, 1343, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbaba_od4_141 :
    m9t13_04bbaba_odBoxOk 4
      ⟨1343, 1375, 128, 38, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbaba_od4_142 :
    m9t13_04bbaba_odBoxOk 4
      ⟨1375, 1407, 128, 38, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbaba_od4_143 :
    m9t13_04bbaba_odBoxOk 4
      ⟨1407, 1439, 128, 38, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbaba_od4_144 :
    m9t13_04bbaba_odBoxOk 4
      ⟨1439, 1471, 128, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbaba_od4_145 :
    m9t13_04bbaba_odBoxOk 4
      ⟨1471, 1503, 128, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbaba_od4_146 :
    m9t13_04bbaba_odBoxOk 4
      ⟨1503, 1535, 128, 37, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbaba_od4_147 :
    m9t13_04bbaba_odBoxOk 4
      ⟨1535, 1567, 128, 37, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbaba_od4_148 :
    m9t13_04bbaba_odBoxOk 4
      ⟨1567, 1599, 128, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbaba_od4_149 :
    m9t13_04bbaba_odBoxOk 4
      ⟨1599, 1663, 128, 36, 9, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbaba_od4_150 :
    m9t13_04bbaba_odBoxOk 4
      ⟨1663, 1727, 128, 36, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbaba_od4_151 :
    m9t13_04bbaba_odBoxOk 4
      ⟨1727, 1791, 128, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbaba_od4_152 :
    m9t13_04bbaba_odBoxOk 4
      ⟨1791, 1855, 128, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbaba_od4_153 :
    m9t13_04bbaba_odBoxOk 4
      ⟨1855, 1919, 128, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbaba_od4_154 :
    m9t13_04bbaba_odBoxOk 4
      ⟨1919, 1983, 128, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbaba_od4_155 :
    m9t13_04bbaba_odBoxOk 4
      ⟨1983, 2047, 128, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbaba_od4_156 :
    m9t13_04bbaba_odBoxOk 4
      ⟨2047, 2111, 128, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbaba_od4_157 :
    m9t13_04bbaba_odBoxOk 4
      ⟨2111, 2175, 128, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbaba_od4_158 :
    m9t13_04bbaba_odBoxOk 4
      ⟨2175, 2303, 128, 32, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbaba_od4_159 :
    m9t13_04bbaba_odBoxOk 4
      ⟨2303, 2431, 128, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbaba_od4_160 :
    m9t13_04bbaba_odBoxOk 4
      ⟨2431, 2559, 128, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbaba_od4_161 :
    m9t13_04bbaba_odBoxOk 4
      ⟨2559, 2687, 128, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbaba_od4_162 :
    m9t13_04bbaba_odBoxOk 4
      ⟨2687, 2815, 128, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbaba_od4_163 :
    m9t13_04bbaba_odBoxOk 4
      ⟨2815, 2943, 128, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbaba_od4_164 :
    m9t13_04bbaba_odBoxOk 4
      ⟨2943, 3071, 128, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbaba_od4_165 :
    m9t13_04bbaba_odBoxOk 4
      ⟨3071, 3199, 128, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbaba_od4_166 :
    m9t13_04bbaba_odBoxOk 4
      ⟨3199, 3455, 128, 24, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbaba_od4_167 :
    m9t13_04bbaba_odBoxOk 4
      ⟨3455, 3711, 128, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbaba_od4_168 :
    m9t13_04bbaba_odBoxOk 4
      ⟨3711, 3967, 128, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbaba_od4_169 :
    m9t13_04bbaba_odBoxOk 4
      ⟨3967, 4223, 128, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbaba_od4_170 :
    m9t13_04bbaba_odBoxOk 4
      ⟨4223, 4479, 128, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbaba_od4_171 :
    m9t13_04bbaba_odBoxOk 4
      ⟨4479, 4735, 128, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbaba_od4_172 :
    m9t13_04bbaba_odBoxOk 4
      ⟨4735, 4991, 128, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbaba_od4_173 :
    m9t13_04bbaba_odBoxOk 4
      ⟨4991, 5247, 128, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbaba_od4_174 :
    m9t13_04bbaba_odBoxOk 4
      ⟨5247, 5503, 128, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbaba_od4_175 :
    m9t13_04bbaba_odBoxOk 4
      ⟨5503, 6015, 128, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbaba_od4_176 :
    m9t13_04bbaba_odBoxOk 4
      ⟨6015, 6144, 128, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbaba_od4_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t13_04bbaba_pPos m9t13_04bbaba_pNeg m9t13_04bbaba_pPosCol m9t13_04bbaba_pNegCol
      4135 4136 11264 11265 8000 4
      48 1
      793 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t13_04bbaba_pPos m9t13_04bbaba_pNeg m9t13_04bbaba_pPosCol m9t13_04bbaba_pNegCol
      4135 4136 11264 11265 8000 4
      48 1
      5 1 (m9t13_04bbaba_od4_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbaba_od4_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbaba_od4_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbaba_od4_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbaba_od4_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbaba_od4_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbaba_od4_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbaba_od4_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbaba_od4_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbaba_od4_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbaba_od4_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbaba_od4_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbaba_od4_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbaba_od4_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbaba_od4_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbaba_od4_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbaba_od4_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbaba_od4_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbaba_od4_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbaba_od4_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbaba_od4_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbaba_od4_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbaba_od4_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbaba_od4_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbaba_od4_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbaba_od4_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbaba_od4_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbaba_od4_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbaba_od4_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbaba_od4_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbaba_od4_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbaba_od4_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbaba_od4_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbaba_od4_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbaba_od4_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbaba_od4_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbaba_od4_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbaba_od4_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbaba_od4_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbaba_od4_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbaba_od4_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbaba_od4_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbaba_od4_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbaba_od4_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbaba_od4_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbaba_od4_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbaba_od4_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbaba_od4_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbaba_od4_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbaba_od4_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbaba_od4_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbaba_od4_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbaba_od4_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbaba_od4_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbaba_od4_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbaba_od4_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbaba_od4_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbaba_od4_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbaba_od4_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbaba_od4_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbaba_od4_59 <|
  hr
private theorem m9t13_04bbaba_od4_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t13_04bbaba_pPos m9t13_04bbaba_pNeg m9t13_04bbaba_pPosCol m9t13_04bbaba_pNegCol
      4135 4136 11264 11265 8000 4
      48 1
      999 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t13_04bbaba_pPos m9t13_04bbaba_pNeg m9t13_04bbaba_pPosCol m9t13_04bbaba_pNegCol
      4135 4136 11264 11265 8000 4
      48 1
      793 128 (m9t13_04bbaba_od4_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbaba_od4_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbaba_od4_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbaba_od4_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbaba_od4_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbaba_od4_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbaba_od4_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbaba_od4_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbaba_od4_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbaba_od4_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbaba_od4_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbaba_od4_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbaba_od4_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbaba_od4_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbaba_od4_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbaba_od4_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbaba_od4_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbaba_od4_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbaba_od4_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbaba_od4_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbaba_od4_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbaba_od4_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbaba_od4_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbaba_od4_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbaba_od4_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbaba_od4_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbaba_od4_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbaba_od4_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbaba_od4_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbaba_od4_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbaba_od4_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbaba_od4_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbaba_od4_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbaba_od4_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbaba_od4_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbaba_od4_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbaba_od4_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbaba_od4_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbaba_od4_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbaba_od4_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbaba_od4_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbaba_od4_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbaba_od4_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbaba_od4_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbaba_od4_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbaba_od4_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbaba_od4_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbaba_od4_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbaba_od4_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbaba_od4_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbaba_od4_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbaba_od4_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbaba_od4_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbaba_od4_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbaba_od4_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbaba_od4_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbaba_od4_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbaba_od4_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbaba_od4_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbaba_od4_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbaba_od4_119 <|
  hr
private theorem m9t13_04bbaba_od4_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t13_04bbaba_pPos m9t13_04bbaba_pNeg m9t13_04bbaba_pPosCol m9t13_04bbaba_pNegCol
      4135 4136 11264 11265 8000 4
      48 1
      999 128 m9t13_04bbaba_od4_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbaba_od4_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbaba_od4_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbaba_od4_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbaba_od4_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbaba_od4_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbaba_od4_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbaba_od4_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbaba_od4_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbaba_od4_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbaba_od4_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbaba_od4_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbaba_od4_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbaba_od4_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbaba_od4_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbaba_od4_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbaba_od4_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbaba_od4_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbaba_od4_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbaba_od4_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbaba_od4_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbaba_od4_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbaba_od4_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbaba_od4_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbaba_od4_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbaba_od4_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbaba_od4_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbaba_od4_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbaba_od4_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbaba_od4_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbaba_od4_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbaba_od4_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbaba_od4_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbaba_od4_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbaba_od4_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbaba_od4_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbaba_od4_155 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbaba_od4_156 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbaba_od4_157 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbaba_od4_158 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbaba_od4_159 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbaba_od4_160 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbaba_od4_161 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbaba_od4_162 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbaba_od4_163 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbaba_od4_164 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbaba_od4_165 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbaba_od4_166 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbaba_od4_167 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbaba_od4_168 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbaba_od4_169 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbaba_od4_170 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbaba_od4_171 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbaba_od4_172 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbaba_od4_173 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbaba_od4_174 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbaba_od4_175 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbaba_od4_176 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m9t13_04bbaba_od4_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t13_04bbaba_pPos m9t13_04bbaba_pNeg m9t13_04bbaba_pPosCol m9t13_04bbaba_pNegCol
      4135 4136 11264 11265 8000 4
      48 1
      5 1 m9t13_04bbaba_od4_boxes = true :=
  m9t13_04bbaba_od4_ok_s0 <|
  m9t13_04bbaba_od4_ok_s1 <|
  m9t13_04bbaba_od4_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
