/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T0904bbabaCore

/-!
# Mixed Odd Chunk 5 for `[0.516875,0.517]x[1.4,1.400125]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [5..5]` for `m9t09_04bbaba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9t09_04bbaba_od5_0 :
    m9t09_04bbaba_odBoxOk 5
      ⟨96, 97, 16, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od5_1 :
    m9t09_04bbaba_odBoxOk 5
      ⟨97, 98, 16, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od5_2 :
    m9t09_04bbaba_odBoxOk 5
      ⟨196, 197, 32, 42, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od5_3 :
    m9t09_04bbaba_odBoxOk 5
      ⟨197, 198, 32, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od5_4 :
    m9t09_04bbaba_odBoxOk 5
      ⟨198, 199, 32, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od5_5 :
    m9t09_04bbaba_odBoxOk 5
      ⟨199, 200, 32, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od5_6 :
    m9t09_04bbaba_odBoxOk 5
      ⟨200, 201, 32, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od5_7 :
    m9t09_04bbaba_odBoxOk 5
      ⟨201, 202, 32, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od5_8 :
    m9t09_04bbaba_odBoxOk 5
      ⟨202, 203, 32, 42, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od5_9 :
    m9t09_04bbaba_odBoxOk 5
      ⟨406, 407, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od5_10 :
    m9t09_04bbaba_odBoxOk 5
      ⟨407, 408, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od5_11 :
    m9t09_04bbaba_odBoxOk 5
      ⟨408, 409, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od5_12 :
    m9t09_04bbaba_odBoxOk 5
      ⟨409, 410, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od5_13 :
    m9t09_04bbaba_odBoxOk 5
      ⟨410, 411, 64, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od5_14 :
    m9t09_04bbaba_odBoxOk 5
      ⟨411, 412, 64, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od5_15 :
    m9t09_04bbaba_odBoxOk 5
      ⟨412, 413, 64, 42, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od5_16 :
    m9t09_04bbaba_odBoxOk 5
      ⟨826, 827, 128, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od5_17 :
    m9t09_04bbaba_odBoxOk 5
      ⟨827, 828, 128, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od5_18 :
    m9t09_04bbaba_odBoxOk 5
      ⟨828, 829, 128, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od5_19 :
    m9t09_04bbaba_odBoxOk 5
      ⟨829, 830, 128, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od5_20 :
    m9t09_04bbaba_odBoxOk 5
      ⟨830, 831, 128, 42, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od5_21 :
    m9t09_04bbaba_odBoxOk 5
      ⟨831, 832, 128, 42, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od5_22 :
    m9t09_04bbaba_odBoxOk 5
      ⟨1664, 1665, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od5_23 :
    m9t09_04bbaba_odBoxOk 5
      ⟨1665, 1666, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od5_24 :
    m9t09_04bbaba_odBoxOk 5
      ⟨1666, 1667, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od5_25 :
    m9t09_04bbaba_odBoxOk 5
      ⟨1667, 1668, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od5_26 :
    m9t09_04bbaba_odBoxOk 5
      ⟨1668, 1669, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od5_27 :
    m9t09_04bbaba_odBoxOk 5
      ⟨1669, 1670, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od5_28 :
    m9t09_04bbaba_odBoxOk 5
      ⟨1670, 1671, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od5_29 :
    m9t09_04bbaba_odBoxOk 5
      ⟨1671, 1672, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od5_30 :
    m9t09_04bbaba_odBoxOk 5
      ⟨1672, 1673, 256, 48, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od5_31 :
    m9t09_04bbaba_odBoxOk 5
      ⟨1673, 1674, 256, 48, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od5_32 :
    m9t09_04bbaba_odBoxOk 5
      ⟨1674, 1675, 256, 48, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od5_33 :
    m9t09_04bbaba_odBoxOk 5
      ⟨1675, 1676, 256, 48, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od5_34 :
    m9t09_04bbaba_odBoxOk 5
      ⟨1676, 1677, 256, 48, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od5_35 :
    m9t09_04bbaba_odBoxOk 5
      ⟨1677, 1678, 256, 48, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od5_36 :
    m9t09_04bbaba_odBoxOk 5
      ⟨1678, 1679, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od5_37 :
    m9t09_04bbaba_odBoxOk 5
      ⟨1679, 1680, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od5_38 :
    m9t09_04bbaba_odBoxOk 5
      ⟨1680, 1681, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od5_39 :
    m9t09_04bbaba_odBoxOk 5
      ⟨1681, 1682, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od5_40 :
    m9t09_04bbaba_odBoxOk 5
      ⟨1682, 1683, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od5_41 :
    m9t09_04bbaba_odBoxOk 5
      ⟨1683, 1684, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od5_42 :
    m9t09_04bbaba_odBoxOk 5
      ⟨1684, 1685, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od5_43 :
    m9t09_04bbaba_odBoxOk 5
      ⟨1685, 1686, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od5_44 :
    m9t09_04bbaba_odBoxOk 5
      ⟨843, 844, 128, 42, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od5_45 :
    m9t09_04bbaba_odBoxOk 5
      ⟨844, 845, 128, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od5_46 :
    m9t09_04bbaba_odBoxOk 5
      ⟨845, 846, 128, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od5_47 :
    m9t09_04bbaba_odBoxOk 5
      ⟨846, 847, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od5_48 :
    m9t09_04bbaba_odBoxOk 5
      ⟨847, 848, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od5_49 :
    m9t09_04bbaba_odBoxOk 5
      ⟨848, 849, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od5_50 :
    m9t09_04bbaba_odBoxOk 5
      ⟨849, 850, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od5_51 :
    m9t09_04bbaba_odBoxOk 5
      ⟨850, 851, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od5_52 :
    m9t09_04bbaba_odBoxOk 5
      ⟨851, 852, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od5_53 :
    m9t09_04bbaba_odBoxOk 5
      ⟨852, 853, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od5_54 :
    m9t09_04bbaba_odBoxOk 5
      ⟨853, 854, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od5_55 :
    m9t09_04bbaba_odBoxOk 5
      ⟨854, 855, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od5_56 :
    m9t09_04bbaba_odBoxOk 5
      ⟨855, 856, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od5_57 :
    m9t09_04bbaba_odBoxOk 5
      ⟨856, 857, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od5_58 :
    m9t09_04bbaba_odBoxOk 5
      ⟨857, 858, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od5_59 :
    m9t09_04bbaba_odBoxOk 5
      ⟨858, 859, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od5_60 :
    m9t09_04bbaba_odBoxOk 5
      ⟨859, 860, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od5_61 :
    m9t09_04bbaba_odBoxOk 5
      ⟨860, 861, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od5_62 :
    m9t09_04bbaba_odBoxOk 5
      ⟨861, 862, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od5_63 :
    m9t09_04bbaba_odBoxOk 5
      ⟨862, 863, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od5_64 :
    m9t09_04bbaba_odBoxOk 5
      ⟨863, 864, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od5_65 :
    m9t09_04bbaba_odBoxOk 5
      ⟨432, 433, 64, 42, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od5_66 :
    m9t09_04bbaba_odBoxOk 5
      ⟨433, 434, 64, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od5_67 :
    m9t09_04bbaba_odBoxOk 5
      ⟨434, 435, 64, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od5_68 :
    m9t09_04bbaba_odBoxOk 5
      ⟨435, 436, 64, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od5_69 :
    m9t09_04bbaba_odBoxOk 5
      ⟨436, 437, 64, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od5_70 :
    m9t09_04bbaba_odBoxOk 5
      ⟨437, 438, 64, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od5_71 :
    m9t09_04bbaba_odBoxOk 5
      ⟨438, 439, 64, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od5_72 :
    m9t09_04bbaba_odBoxOk 5
      ⟨439, 440, 64, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od5_73 :
    m9t09_04bbaba_odBoxOk 5
      ⟨440, 441, 64, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od5_74 :
    m9t09_04bbaba_odBoxOk 5
      ⟨441, 442, 64, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od5_75 :
    m9t09_04bbaba_odBoxOk 5
      ⟨442, 443, 64, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od5_76 :
    m9t09_04bbaba_odBoxOk 5
      ⟨443, 444, 64, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od5_77 :
    m9t09_04bbaba_odBoxOk 5
      ⟨444, 445, 64, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od5_78 :
    m9t09_04bbaba_odBoxOk 5
      ⟨445, 446, 64, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od5_79 :
    m9t09_04bbaba_odBoxOk 5
      ⟨446, 447, 64, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od5_80 :
    m9t09_04bbaba_odBoxOk 5
      ⟨447, 448, 64, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od5_81 :
    m9t09_04bbaba_odBoxOk 5
      ⟨448, 449, 64, 41, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od5_82 :
    m9t09_04bbaba_odBoxOk 5
      ⟨449, 450, 64, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od5_83 :
    m9t09_04bbaba_odBoxOk 5
      ⟨450, 451, 64, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od5_84 :
    m9t09_04bbaba_odBoxOk 5
      ⟨451, 452, 64, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od5_85 :
    m9t09_04bbaba_odBoxOk 5
      ⟨452, 453, 64, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od5_86 :
    m9t09_04bbaba_odBoxOk 5
      ⟨453, 454, 64, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od5_87 :
    m9t09_04bbaba_odBoxOk 5
      ⟨454, 455, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od5_88 :
    m9t09_04bbaba_odBoxOk 5
      ⟨455, 456, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od5_89 :
    m9t09_04bbaba_odBoxOk 5
      ⟨456, 457, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od5_90 :
    m9t09_04bbaba_odBoxOk 5
      ⟨457, 458, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od5_91 :
    m9t09_04bbaba_odBoxOk 5
      ⟨458, 459, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od5_92 :
    m9t09_04bbaba_odBoxOk 5
      ⟨459, 460, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od5_93 :
    m9t09_04bbaba_odBoxOk 5
      ⟨460, 461, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od5_94 :
    m9t09_04bbaba_odBoxOk 5
      ⟨461, 462, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od5_95 :
    m9t09_04bbaba_odBoxOk 5
      ⟨462, 463, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od5_96 :
    m9t09_04bbaba_odBoxOk 5
      ⟨463, 464, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od5_97 :
    m9t09_04bbaba_odBoxOk 5
      ⟨464, 465, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od5_98 :
    m9t09_04bbaba_odBoxOk 5
      ⟨465, 467, 64, 41, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od5_99 :
    m9t09_04bbaba_odBoxOk 5
      ⟨467, 469, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od5_100 :
    m9t09_04bbaba_odBoxOk 5
      ⟨469, 471, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od5_101 :
    m9t09_04bbaba_odBoxOk 5
      ⟨471, 473, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od5_102 :
    m9t09_04bbaba_odBoxOk 5
      ⟨473, 475, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od5_103 :
    m9t09_04bbaba_odBoxOk 5
      ⟨475, 477, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od5_104 :
    m9t09_04bbaba_odBoxOk 5
      ⟨477, 479, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od5_105 :
    m9t09_04bbaba_odBoxOk 5
      ⟨479, 481, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od5_106 :
    m9t09_04bbaba_odBoxOk 5
      ⟨481, 483, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od5_107 :
    m9t09_04bbaba_odBoxOk 5
      ⟨483, 485, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od5_108 :
    m9t09_04bbaba_odBoxOk 5
      ⟨485, 487, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od5_109 :
    m9t09_04bbaba_odBoxOk 5
      ⟨487, 489, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od5_110 :
    m9t09_04bbaba_odBoxOk 5
      ⟨489, 491, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od5_111 :
    m9t09_04bbaba_odBoxOk 5
      ⟨491, 495, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od5_112 :
    m9t09_04bbaba_odBoxOk 5
      ⟨495, 499, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od5_113 :
    m9t09_04bbaba_odBoxOk 5
      ⟨499, 503, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od5_114 :
    m9t09_04bbaba_odBoxOk 5
      ⟨503, 507, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od5_115 :
    m9t09_04bbaba_odBoxOk 5
      ⟨507, 511, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od5_116 :
    m9t09_04bbaba_odBoxOk 5
      ⟨511, 515, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od5_117 :
    m9t09_04bbaba_odBoxOk 5
      ⟨515, 519, 64, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od5_118 :
    m9t09_04bbaba_odBoxOk 5
      ⟨519, 523, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od5_119 :
    m9t09_04bbaba_odBoxOk 5
      ⟨523, 527, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od5_120 :
    m9t09_04bbaba_odBoxOk 5
      ⟨527, 531, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od5_121 :
    m9t09_04bbaba_odBoxOk 5
      ⟨531, 535, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od5_122 :
    m9t09_04bbaba_odBoxOk 5
      ⟨535, 539, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od5_123 :
    m9t09_04bbaba_odBoxOk 5
      ⟨539, 543, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od5_124 :
    m9t09_04bbaba_odBoxOk 5
      ⟨543, 551, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od5_125 :
    m9t09_04bbaba_odBoxOk 5
      ⟨551, 559, 64, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od5_126 :
    m9t09_04bbaba_odBoxOk 5
      ⟨559, 567, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od5_127 :
    m9t09_04bbaba_odBoxOk 5
      ⟨567, 575, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od5_128 :
    m9t09_04bbaba_odBoxOk 5
      ⟨575, 583, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od5_129 :
    m9t09_04bbaba_odBoxOk 5
      ⟨583, 591, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od5_130 :
    m9t09_04bbaba_odBoxOk 5
      ⟨591, 599, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od5_131 :
    m9t09_04bbaba_odBoxOk 5
      ⟨599, 607, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od5_132 :
    m9t09_04bbaba_odBoxOk 5
      ⟨607, 615, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od5_133 :
    m9t09_04bbaba_odBoxOk 5
      ⟨615, 623, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od5_134 :
    m9t09_04bbaba_odBoxOk 5
      ⟨623, 631, 64, 39, 9, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od5_135 :
    m9t09_04bbaba_odBoxOk 5
      ⟨631, 639, 64, 39, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od5_136 :
    m9t09_04bbaba_odBoxOk 5
      ⟨639, 647, 64, 39, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od5_137 :
    m9t09_04bbaba_odBoxOk 5
      ⟨647, 655, 64, 38, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od5_138 :
    m9t09_04bbaba_odBoxOk 5
      ⟨655, 663, 64, 38, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od5_139 :
    m9t09_04bbaba_odBoxOk 5
      ⟨663, 671, 64, 38, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od5_140 :
    m9t09_04bbaba_odBoxOk 5
      ⟨671, 679, 64, 38, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od5_141 :
    m9t09_04bbaba_odBoxOk 5
      ⟨679, 695, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od5_142 :
    m9t09_04bbaba_odBoxOk 5
      ⟨695, 711, 64, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od5_143 :
    m9t09_04bbaba_odBoxOk 5
      ⟨711, 727, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od5_144 :
    m9t09_04bbaba_odBoxOk 5
      ⟨727, 743, 64, 37, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od5_145 :
    m9t09_04bbaba_odBoxOk 5
      ⟨743, 759, 64, 37, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od5_146 :
    m9t09_04bbaba_odBoxOk 5
      ⟨759, 775, 64, 37, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od5_147 :
    m9t09_04bbaba_odBoxOk 5
      ⟨775, 791, 64, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od5_148 :
    m9t09_04bbaba_odBoxOk 5
      ⟨791, 807, 64, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od5_149 :
    m9t09_04bbaba_odBoxOk 5
      ⟨807, 823, 64, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od5_150 :
    m9t09_04bbaba_odBoxOk 5
      ⟨823, 839, 64, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od5_151 :
    m9t09_04bbaba_odBoxOk 5
      ⟨839, 855, 64, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od5_152 :
    m9t09_04bbaba_odBoxOk 5
      ⟨855, 871, 64, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od5_153 :
    m9t09_04bbaba_odBoxOk 5
      ⟨871, 887, 64, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od5_154 :
    m9t09_04bbaba_odBoxOk 5
      ⟨887, 903, 64, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od5_155 :
    m9t09_04bbaba_odBoxOk 5
      ⟨903, 919, 64, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od5_156 :
    m9t09_04bbaba_odBoxOk 5
      ⟨919, 935, 64, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od5_157 :
    m9t09_04bbaba_odBoxOk 5
      ⟨935, 951, 64, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od5_158 :
    m9t09_04bbaba_odBoxOk 5
      ⟨951, 967, 64, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od5_159 :
    m9t09_04bbaba_odBoxOk 5
      ⟨967, 983, 64, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od5_160 :
    m9t09_04bbaba_odBoxOk 5
      ⟨983, 1015, 64, 33, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od5_161 :
    m9t09_04bbaba_odBoxOk 5
      ⟨1015, 1047, 64, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od5_162 :
    m9t09_04bbaba_odBoxOk 5
      ⟨1047, 1079, 64, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od5_163 :
    m9t09_04bbaba_odBoxOk 5
      ⟨1079, 1111, 64, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od5_164 :
    m9t09_04bbaba_odBoxOk 5
      ⟨1111, 1143, 64, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od5_165 :
    m9t09_04bbaba_odBoxOk 5
      ⟨1143, 1175, 64, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od5_166 :
    m9t09_04bbaba_odBoxOk 5
      ⟨1175, 1207, 64, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od5_167 :
    m9t09_04bbaba_odBoxOk 5
      ⟨1207, 1239, 64, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od5_168 :
    m9t09_04bbaba_odBoxOk 5
      ⟨1239, 1271, 64, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od5_169 :
    m9t09_04bbaba_odBoxOk 5
      ⟨1271, 1303, 64, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od5_170 :
    m9t09_04bbaba_odBoxOk 5
      ⟨1303, 1335, 64, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od5_171 :
    m9t09_04bbaba_odBoxOk 5
      ⟨1335, 1367, 64, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od5_172 :
    m9t09_04bbaba_odBoxOk 5
      ⟨1367, 1399, 64, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od5_173 :
    m9t09_04bbaba_odBoxOk 5
      ⟨1399, 1431, 64, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od5_174 :
    m9t09_04bbaba_odBoxOk 5
      ⟨1431, 1495, 64, 26, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od5_175 :
    m9t09_04bbaba_odBoxOk 5
      ⟨1495, 1559, 64, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od5_176 :
    m9t09_04bbaba_odBoxOk 5
      ⟨1559, 1623, 64, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od5_177 :
    m9t09_04bbaba_odBoxOk 5
      ⟨1623, 1687, 64, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od5_178 :
    m9t09_04bbaba_odBoxOk 5
      ⟨1687, 1751, 64, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od5_179 :
    m9t09_04bbaba_odBoxOk 5
      ⟨1751, 1815, 64, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od5_180 :
    m9t09_04bbaba_odBoxOk 5
      ⟨1815, 1879, 64, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od5_181 :
    m9t09_04bbaba_odBoxOk 5
      ⟨1879, 1943, 64, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od5_182 :
    m9t09_04bbaba_odBoxOk 5
      ⟨1943, 2007, 64, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od5_183 :
    m9t09_04bbaba_odBoxOk 5
      ⟨2007, 2071, 64, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od5_184 :
    m9t09_04bbaba_odBoxOk 5
      ⟨2071, 2135, 64, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od5_185 :
    m9t09_04bbaba_odBoxOk 5
      ⟨2135, 2199, 64, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od5_186 :
    m9t09_04bbaba_odBoxOk 5
      ⟨2199, 2263, 64, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od5_187 :
    m9t09_04bbaba_odBoxOk 5
      ⟨2263, 2327, 64, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od5_188 :
    m9t09_04bbaba_odBoxOk 5
      ⟨2327, 2455, 64, 12, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od5_189 :
    m9t09_04bbaba_odBoxOk 5
      ⟨2455, 2583, 64, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od5_190 :
    m9t09_04bbaba_odBoxOk 5
      ⟨2583, 2711, 64, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od5_191 :
    m9t09_04bbaba_odBoxOk 5
      ⟨2711, 2839, 64, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od5_192 :
    m9t09_04bbaba_odBoxOk 5
      ⟨5678, 5911, 128, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od5_193 :
    m9t09_04bbaba_odBoxOk 5
      ⟨5911, 6144, 128, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od5_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t09_04bbaba_pPos m9t09_04bbaba_pNeg m9t09_04bbaba_pPosCol m9t09_04bbaba_pNegCol
      4135 4136 11200 11201 8000 5
      48 1
      859 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t09_04bbaba_pPos m9t09_04bbaba_pNeg m9t09_04bbaba_pPosCol m9t09_04bbaba_pNegCol
      4135 4136 11200 11201 8000 5
      48 1
      6 1 (m9t09_04bbaba_od5_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od5_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od5_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od5_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od5_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od5_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od5_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od5_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od5_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od5_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od5_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od5_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od5_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od5_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od5_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od5_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od5_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od5_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od5_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od5_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od5_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od5_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od5_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od5_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od5_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od5_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od5_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od5_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od5_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od5_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od5_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od5_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od5_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od5_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od5_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od5_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od5_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od5_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od5_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od5_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od5_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od5_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od5_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od5_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od5_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od5_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od5_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od5_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od5_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od5_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od5_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od5_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od5_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od5_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od5_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od5_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od5_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od5_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od5_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od5_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od5_59 <|
  hr
private theorem m9t09_04bbaba_od5_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t09_04bbaba_pPos m9t09_04bbaba_pNeg m9t09_04bbaba_pPosCol m9t09_04bbaba_pNegCol
      4135 4136 11200 11201 8000 5
      48 1
      527 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t09_04bbaba_pPos m9t09_04bbaba_pNeg m9t09_04bbaba_pPosCol m9t09_04bbaba_pNegCol
      4135 4136 11200 11201 8000 5
      48 1
      859 128 (m9t09_04bbaba_od5_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od5_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od5_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od5_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od5_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od5_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od5_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od5_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od5_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od5_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od5_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od5_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od5_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od5_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od5_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od5_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od5_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od5_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od5_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od5_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od5_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od5_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od5_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od5_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od5_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od5_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od5_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od5_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od5_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od5_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od5_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od5_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od5_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od5_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od5_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od5_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od5_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od5_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od5_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od5_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od5_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od5_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od5_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od5_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od5_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od5_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od5_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od5_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od5_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od5_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od5_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od5_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od5_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od5_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od5_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od5_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od5_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od5_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od5_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od5_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od5_119 <|
  hr
private theorem m9t09_04bbaba_od5_ok_s2 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t09_04bbaba_pPos m9t09_04bbaba_pNeg m9t09_04bbaba_pPosCol m9t09_04bbaba_pNegCol
      4135 4136 11200 11201 8000 5
      48 1
      1815 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t09_04bbaba_pPos m9t09_04bbaba_pNeg m9t09_04bbaba_pPosCol m9t09_04bbaba_pNegCol
      4135 4136 11200 11201 8000 5
      48 1
      527 64 (m9t09_04bbaba_od5_boxes_c2 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od5_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od5_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od5_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od5_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od5_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od5_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od5_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od5_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od5_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od5_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od5_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od5_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od5_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od5_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od5_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od5_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od5_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od5_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od5_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od5_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od5_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od5_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od5_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od5_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od5_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od5_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od5_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od5_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od5_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od5_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od5_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od5_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od5_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od5_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od5_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od5_155 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od5_156 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od5_157 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od5_158 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od5_159 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od5_160 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od5_161 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od5_162 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od5_163 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od5_164 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od5_165 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od5_166 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od5_167 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od5_168 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od5_169 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od5_170 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od5_171 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od5_172 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od5_173 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od5_174 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od5_175 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od5_176 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od5_177 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od5_178 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od5_179 <|
  hr
private theorem m9t09_04bbaba_od5_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t09_04bbaba_pPos m9t09_04bbaba_pNeg m9t09_04bbaba_pPosCol m9t09_04bbaba_pNegCol
      4135 4136 11200 11201 8000 5
      48 1
      1815 64 m9t09_04bbaba_od5_boxes_c3 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od5_180 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od5_181 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od5_182 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od5_183 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od5_184 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od5_185 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od5_186 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od5_187 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od5_188 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od5_189 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od5_190 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od5_191 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od5_192 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od5_193 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m9t09_04bbaba_od5_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t09_04bbaba_pPos m9t09_04bbaba_pNeg m9t09_04bbaba_pPosCol m9t09_04bbaba_pNegCol
      4135 4136 11200 11201 8000 5
      48 1
      6 1 m9t09_04bbaba_od5_boxes = true :=
  m9t09_04bbaba_od5_ok_s0 <|
  m9t09_04bbaba_od5_ok_s1 <|
  m9t09_04bbaba_od5_ok_s2 <|
  m9t09_04bbaba_od5_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
