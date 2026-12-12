/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7Ba13bbCore

/-!
# Mixed Odd Chunk 4 for `[0.51425,0.515]x[1.3125,1.315]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [4..4]` for `m7ba_13bb` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m7ba_13bb_od4_0 :
    m7ba_13bb_odBoxOk 4
      ⟨40, 41, 8, 43, 10, 4, true⟩ = true := by
  decide +kernel
private theorem m7ba_13bb_od4_1 :
    m7ba_13bb_odBoxOk 4
      ⟨41, 42, 8, 43, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_13bb_od4_2 :
    m7ba_13bb_odBoxOk 4
      ⟨42, 43, 8, 43, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_13bb_od4_3 :
    m7ba_13bb_odBoxOk 4
      ⟨43, 44, 8, 43, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_13bb_od4_4 :
    m7ba_13bb_odBoxOk 4
      ⟨88, 89, 16, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_13bb_od4_5 :
    m7ba_13bb_odBoxOk 4
      ⟨89, 90, 16, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_13bb_od4_6 :
    m7ba_13bb_odBoxOk 4
      ⟨90, 91, 16, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_13bb_od4_7 :
    m7ba_13bb_odBoxOk 4
      ⟨91, 92, 16, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_13bb_od4_8 :
    m7ba_13bb_odBoxOk 4
      ⟨92, 93, 16, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_13bb_od4_9 :
    m7ba_13bb_odBoxOk 4
      ⟨186, 187, 32, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_13bb_od4_10 :
    m7ba_13bb_odBoxOk 4
      ⟨187, 188, 32, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_13bb_od4_11 :
    m7ba_13bb_odBoxOk 4
      ⟨188, 189, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_13bb_od4_12 :
    m7ba_13bb_odBoxOk 4
      ⟨189, 190, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_13bb_od4_13 :
    m7ba_13bb_odBoxOk 4
      ⟨190, 191, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_13bb_od4_14 :
    m7ba_13bb_odBoxOk 4
      ⟨382, 383, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_13bb_od4_15 :
    m7ba_13bb_odBoxOk 4
      ⟨383, 384, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_13bb_od4_16 :
    m7ba_13bb_odBoxOk 4
      ⟨384, 385, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_13bb_od4_17 :
    m7ba_13bb_odBoxOk 4
      ⟨385, 386, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_13bb_od4_18 :
    m7ba_13bb_odBoxOk 4
      ⟨772, 773, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_13bb_od4_19 :
    m7ba_13bb_odBoxOk 4
      ⟨773, 774, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_13bb_od4_20 :
    m7ba_13bb_odBoxOk 4
      ⟨774, 775, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_13bb_od4_21 :
    m7ba_13bb_odBoxOk 4
      ⟨1550, 1551, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_13bb_od4_22 :
    m7ba_13bb_odBoxOk 4
      ⟨1551, 1552, 256, 48, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_13bb_od4_23 :
    m7ba_13bb_odBoxOk 4
      ⟨1552, 1553, 256, 48, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_13bb_od4_24 :
    m7ba_13bb_odBoxOk 4
      ⟨3106, 3107, 512, 48, 18, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_13bb_od4_25 :
    m7ba_13bb_odBoxOk 4
      ⟨3107, 3108, 512, 48, 16, 2, false⟩ = true := by
  decide +kernel
private theorem m7ba_13bb_od4_26 :
    m7ba_13bb_odBoxOk 4
      ⟨3108, 3109, 512, 48, 16, 2, false⟩ = true := by
  decide +kernel
private theorem m7ba_13bb_od4_27 :
    m7ba_13bb_odBoxOk 4
      ⟨3109, 3111, 512, 48, 17, 2, false⟩ = true := by
  decide +kernel
private theorem m7ba_13bb_od4_28 :
    m7ba_13bb_odBoxOk 4
      ⟨3111, 3113, 512, 48, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_13bb_od4_29 :
    m7ba_13bb_odBoxOk 4
      ⟨3113, 3117, 512, 42, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_13bb_od4_30 :
    m7ba_13bb_odBoxOk 4
      ⟨3117, 3121, 512, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_13bb_od4_31 :
    m7ba_13bb_odBoxOk 4
      ⟨3121, 3125, 512, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_13bb_od4_32 :
    m7ba_13bb_odBoxOk 4
      ⟨3125, 3133, 512, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_13bb_od4_33 :
    m7ba_13bb_odBoxOk 4
      ⟨3133, 3141, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_13bb_od4_34 :
    m7ba_13bb_odBoxOk 4
      ⟨3141, 3149, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_13bb_od4_35 :
    m7ba_13bb_odBoxOk 4
      ⟨3149, 3165, 512, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_13bb_od4_36 :
    m7ba_13bb_odBoxOk 4
      ⟨3165, 3181, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_13bb_od4_37 :
    m7ba_13bb_odBoxOk 4
      ⟨3181, 3197, 512, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_13bb_od4_38 :
    m7ba_13bb_odBoxOk 4
      ⟨3197, 3213, 512, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_13bb_od4_39 :
    m7ba_13bb_odBoxOk 4
      ⟨3213, 3229, 512, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_13bb_od4_40 :
    m7ba_13bb_odBoxOk 4
      ⟨3229, 3261, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_13bb_od4_41 :
    m7ba_13bb_odBoxOk 4
      ⟨3261, 3293, 512, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_13bb_od4_42 :
    m7ba_13bb_odBoxOk 4
      ⟨3293, 3325, 512, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_13bb_od4_43 :
    m7ba_13bb_odBoxOk 4
      ⟨3325, 3357, 512, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_13bb_od4_44 :
    m7ba_13bb_odBoxOk 4
      ⟨3357, 3389, 512, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_13bb_od4_45 :
    m7ba_13bb_odBoxOk 4
      ⟨3389, 3421, 512, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_13bb_od4_46 :
    m7ba_13bb_odBoxOk 4
      ⟨3421, 3453, 512, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_13bb_od4_47 :
    m7ba_13bb_odBoxOk 4
      ⟨3453, 3485, 512, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_13bb_od4_48 :
    m7ba_13bb_odBoxOk 4
      ⟨3485, 3549, 512, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_13bb_od4_49 :
    m7ba_13bb_odBoxOk 4
      ⟨3549, 3613, 512, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_13bb_od4_50 :
    m7ba_13bb_odBoxOk 4
      ⟨3613, 3677, 512, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_13bb_od4_51 :
    m7ba_13bb_odBoxOk 4
      ⟨3677, 3741, 512, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_13bb_od4_52 :
    m7ba_13bb_odBoxOk 4
      ⟨3741, 3805, 512, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_13bb_od4_53 :
    m7ba_13bb_odBoxOk 4
      ⟨3805, 3869, 512, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_13bb_od4_54 :
    m7ba_13bb_odBoxOk 4
      ⟨3869, 3933, 512, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_13bb_od4_55 :
    m7ba_13bb_odBoxOk 4
      ⟨3933, 3997, 512, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_13bb_od4_56 :
    m7ba_13bb_odBoxOk 4
      ⟨3997, 4061, 512, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_13bb_od4_57 :
    m7ba_13bb_odBoxOk 4
      ⟨4061, 4125, 512, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_13bb_od4_58 :
    m7ba_13bb_odBoxOk 4
      ⟨4125, 4189, 512, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_13bb_od4_59 :
    m7ba_13bb_odBoxOk 4
      ⟨4189, 4253, 512, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_13bb_od4_60 :
    m7ba_13bb_odBoxOk 4
      ⟨4253, 4317, 512, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_13bb_od4_61 :
    m7ba_13bb_odBoxOk 4
      ⟨4317, 4381, 512, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_13bb_od4_62 :
    m7ba_13bb_odBoxOk 4
      ⟨4381, 4445, 512, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_13bb_od4_63 :
    m7ba_13bb_odBoxOk 4
      ⟨4445, 4509, 512, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_13bb_od4_64 :
    m7ba_13bb_odBoxOk 4
      ⟨4509, 4573, 512, 40, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_13bb_od4_65 :
    m7ba_13bb_odBoxOk 4
      ⟨4573, 4637, 512, 40, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_13bb_od4_66 :
    m7ba_13bb_odBoxOk 4
      ⟨4637, 4701, 512, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_13bb_od4_67 :
    m7ba_13bb_odBoxOk 4
      ⟨4701, 4765, 512, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_13bb_od4_68 :
    m7ba_13bb_odBoxOk 4
      ⟨4765, 4829, 512, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_13bb_od4_69 :
    m7ba_13bb_odBoxOk 4
      ⟨4829, 4893, 512, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_13bb_od4_70 :
    m7ba_13bb_odBoxOk 4
      ⟨4893, 4957, 512, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_13bb_od4_71 :
    m7ba_13bb_odBoxOk 4
      ⟨4957, 5021, 512, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_13bb_od4_72 :
    m7ba_13bb_odBoxOk 4
      ⟨5021, 5085, 512, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_13bb_od4_73 :
    m7ba_13bb_odBoxOk 4
      ⟨5085, 5149, 512, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_13bb_od4_74 :
    m7ba_13bb_odBoxOk 4
      ⟨5149, 5213, 512, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_13bb_od4_75 :
    m7ba_13bb_odBoxOk 4
      ⟨5213, 5277, 512, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_13bb_od4_76 :
    m7ba_13bb_odBoxOk 4
      ⟨5277, 5341, 512, 38, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_13bb_od4_77 :
    m7ba_13bb_odBoxOk 4
      ⟨5341, 5405, 512, 38, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_13bb_od4_78 :
    m7ba_13bb_odBoxOk 4
      ⟨5405, 5533, 512, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_13bb_od4_79 :
    m7ba_13bb_odBoxOk 4
      ⟨5533, 5661, 512, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_13bb_od4_80 :
    m7ba_13bb_odBoxOk 4
      ⟨5661, 5789, 512, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_13bb_od4_81 :
    m7ba_13bb_odBoxOk 4
      ⟨5789, 5917, 512, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_13bb_od4_82 :
    m7ba_13bb_odBoxOk 4
      ⟨5917, 6045, 512, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_13bb_od4_83 :
    m7ba_13bb_odBoxOk 4
      ⟨6045, 6173, 512, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_13bb_od4_84 :
    m7ba_13bb_odBoxOk 4
      ⟨6173, 6301, 512, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_13bb_od4_85 :
    m7ba_13bb_odBoxOk 4
      ⟨6301, 6429, 512, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_13bb_od4_86 :
    m7ba_13bb_odBoxOk 4
      ⟨6429, 6557, 512, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_13bb_od4_87 :
    m7ba_13bb_odBoxOk 4
      ⟨6557, 6685, 512, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_13bb_od4_88 :
    m7ba_13bb_odBoxOk 4
      ⟨6685, 6813, 512, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_13bb_od4_89 :
    m7ba_13bb_odBoxOk 4
      ⟨6813, 6941, 512, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_13bb_od4_90 :
    m7ba_13bb_odBoxOk 4
      ⟨6941, 7069, 512, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_13bb_od4_91 :
    m7ba_13bb_odBoxOk 4
      ⟨7069, 7197, 512, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_13bb_od4_92 :
    m7ba_13bb_odBoxOk 4
      ⟨7197, 7325, 512, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_13bb_od4_93 :
    m7ba_13bb_odBoxOk 4
      ⟨7325, 7453, 512, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_13bb_od4_94 :
    m7ba_13bb_odBoxOk 4
      ⟨7453, 7581, 512, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_13bb_od4_95 :
    m7ba_13bb_odBoxOk 4
      ⟨7581, 7837, 512, 34, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_13bb_od4_96 :
    m7ba_13bb_odBoxOk 4
      ⟨7837, 8093, 512, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_13bb_od4_97 :
    m7ba_13bb_odBoxOk 4
      ⟨8093, 8349, 512, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_13bb_od4_98 :
    m7ba_13bb_odBoxOk 4
      ⟨8349, 8605, 512, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_13bb_od4_99 :
    m7ba_13bb_odBoxOk 4
      ⟨8605, 8861, 512, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_13bb_od4_100 :
    m7ba_13bb_odBoxOk 4
      ⟨8861, 9117, 512, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_13bb_od4_101 :
    m7ba_13bb_odBoxOk 4
      ⟨9117, 9373, 512, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_13bb_od4_102 :
    m7ba_13bb_odBoxOk 4
      ⟨9373, 9629, 512, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_13bb_od4_103 :
    m7ba_13bb_odBoxOk 4
      ⟨9629, 9885, 512, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_13bb_od4_104 :
    m7ba_13bb_odBoxOk 4
      ⟨9885, 10141, 512, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_13bb_od4_105 :
    m7ba_13bb_odBoxOk 4
      ⟨10141, 10397, 512, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_13bb_od4_106 :
    m7ba_13bb_odBoxOk 4
      ⟨10397, 10653, 512, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_13bb_od4_107 :
    m7ba_13bb_odBoxOk 4
      ⟨10653, 10909, 512, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_13bb_od4_108 :
    m7ba_13bb_odBoxOk 4
      ⟨10909, 11421, 512, 27, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_13bb_od4_109 :
    m7ba_13bb_odBoxOk 4
      ⟨11421, 11933, 512, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_13bb_od4_110 :
    m7ba_13bb_odBoxOk 4
      ⟨11933, 12445, 512, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_13bb_od4_111 :
    m7ba_13bb_odBoxOk 4
      ⟨12445, 12957, 512, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_13bb_od4_112 :
    m7ba_13bb_odBoxOk 4
      ⟨12957, 13469, 512, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_13bb_od4_113 :
    m7ba_13bb_odBoxOk 4
      ⟨13469, 13981, 512, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_13bb_od4_114 :
    m7ba_13bb_odBoxOk 4
      ⟨13981, 14493, 512, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_13bb_od4_115 :
    m7ba_13bb_odBoxOk 4
      ⟨14493, 15005, 512, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_13bb_od4_116 :
    m7ba_13bb_odBoxOk 4
      ⟨15005, 15517, 512, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_13bb_od4_117 :
    m7ba_13bb_odBoxOk 4
      ⟨15517, 16029, 512, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_13bb_od4_118 :
    m7ba_13bb_odBoxOk 4
      ⟨16029, 16541, 512, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_13bb_od4_119 :
    m7ba_13bb_odBoxOk 4
      ⟨16541, 17053, 512, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_13bb_od4_120 :
    m7ba_13bb_odBoxOk 4
      ⟨17053, 18077, 512, 15, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_13bb_od4_121 :
    m7ba_13bb_odBoxOk 4
      ⟨18077, 19101, 512, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_13bb_od4_122 :
    m7ba_13bb_odBoxOk 4
      ⟨19101, 20125, 512, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_13bb_od4_123 :
    m7ba_13bb_odBoxOk 4
      ⟨20125, 21149, 512, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_13bb_od4_124 :
    m7ba_13bb_odBoxOk 4
      ⟨21149, 22173, 512, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_13bb_od4_125 :
    m7ba_13bb_odBoxOk 4
      ⟨22173, 23197, 512, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_13bb_od4_126 :
    m7ba_13bb_odBoxOk 4
      ⟨23197, 24576, 512, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_13bb_od4_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7ba_13bb_pPos m7ba_13bb_pNeg m7ba_13bb_pPosCol m7ba_13bb_pNegCol
      2057 2060 5250 5260 4000 4
      48 1
      4253 512 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7ba_13bb_pPos m7ba_13bb_pNeg m7ba_13bb_pPosCol m7ba_13bb_pNegCol
      2057 2060 5250 5260 4000 4
      48 1
      5 1 (m7ba_13bb_od4_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_13bb_od4_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_13bb_od4_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_13bb_od4_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_13bb_od4_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_13bb_od4_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_13bb_od4_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_13bb_od4_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_13bb_od4_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_13bb_od4_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_13bb_od4_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_13bb_od4_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_13bb_od4_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_13bb_od4_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_13bb_od4_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_13bb_od4_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_13bb_od4_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_13bb_od4_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_13bb_od4_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_13bb_od4_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_13bb_od4_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_13bb_od4_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_13bb_od4_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_13bb_od4_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_13bb_od4_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_13bb_od4_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_13bb_od4_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_13bb_od4_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_13bb_od4_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_13bb_od4_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_13bb_od4_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_13bb_od4_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_13bb_od4_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_13bb_od4_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_13bb_od4_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_13bb_od4_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_13bb_od4_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_13bb_od4_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_13bb_od4_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_13bb_od4_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_13bb_od4_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_13bb_od4_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_13bb_od4_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_13bb_od4_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_13bb_od4_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_13bb_od4_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_13bb_od4_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_13bb_od4_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_13bb_od4_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_13bb_od4_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_13bb_od4_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_13bb_od4_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_13bb_od4_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_13bb_od4_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_13bb_od4_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_13bb_od4_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_13bb_od4_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_13bb_od4_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_13bb_od4_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_13bb_od4_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_13bb_od4_59 <|
  hr
private theorem m7ba_13bb_od4_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7ba_13bb_pPos m7ba_13bb_pNeg m7ba_13bb_pPosCol m7ba_13bb_pNegCol
      2057 2060 5250 5260 4000 4
      48 1
      17053 512 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7ba_13bb_pPos m7ba_13bb_pNeg m7ba_13bb_pPosCol m7ba_13bb_pNegCol
      2057 2060 5250 5260 4000 4
      48 1
      4253 512 (m7ba_13bb_od4_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_13bb_od4_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_13bb_od4_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_13bb_od4_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_13bb_od4_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_13bb_od4_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_13bb_od4_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_13bb_od4_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_13bb_od4_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_13bb_od4_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_13bb_od4_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_13bb_od4_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_13bb_od4_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_13bb_od4_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_13bb_od4_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_13bb_od4_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_13bb_od4_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_13bb_od4_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_13bb_od4_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_13bb_od4_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_13bb_od4_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_13bb_od4_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_13bb_od4_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_13bb_od4_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_13bb_od4_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_13bb_od4_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_13bb_od4_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_13bb_od4_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_13bb_od4_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_13bb_od4_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_13bb_od4_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_13bb_od4_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_13bb_od4_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_13bb_od4_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_13bb_od4_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_13bb_od4_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_13bb_od4_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_13bb_od4_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_13bb_od4_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_13bb_od4_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_13bb_od4_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_13bb_od4_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_13bb_od4_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_13bb_od4_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_13bb_od4_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_13bb_od4_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_13bb_od4_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_13bb_od4_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_13bb_od4_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_13bb_od4_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_13bb_od4_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_13bb_od4_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_13bb_od4_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_13bb_od4_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_13bb_od4_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_13bb_od4_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_13bb_od4_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_13bb_od4_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_13bb_od4_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_13bb_od4_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_13bb_od4_119 <|
  hr
private theorem m7ba_13bb_od4_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7ba_13bb_pPos m7ba_13bb_pNeg m7ba_13bb_pPosCol m7ba_13bb_pNegCol
      2057 2060 5250 5260 4000 4
      48 1
      17053 512 m7ba_13bb_od4_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_13bb_od4_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_13bb_od4_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_13bb_od4_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_13bb_od4_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_13bb_od4_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_13bb_od4_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_13bb_od4_126 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m7ba_13bb_od4_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7ba_13bb_pPos m7ba_13bb_pNeg m7ba_13bb_pPosCol m7ba_13bb_pNegCol
      2057 2060 5250 5260 4000 4
      48 1
      5 1 m7ba_13bb_od4_boxes = true :=
  m7ba_13bb_od4_ok_s0 <|
  m7ba_13bb_od4_ok_s1 <|
  m7ba_13bb_od4_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
