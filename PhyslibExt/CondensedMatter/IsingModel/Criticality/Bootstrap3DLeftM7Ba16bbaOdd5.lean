/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7Ba16bbaCore

/-!
# Mixed Odd Chunk 5 for `[0.51425,0.515]x[1.3275,1.32875]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [5..5]` for `m7ba_16bba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m7ba_16bba_od5_0 :
    m7ba_16bba_odBoxOk 5
      ⟨96, 97, 16, 42, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_16bba_od5_1 :
    m7ba_16bba_odBoxOk 5
      ⟨97, 98, 16, 42, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_16bba_od5_2 :
    m7ba_16bba_odBoxOk 5
      ⟨98, 99, 16, 42, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_16bba_od5_3 :
    m7ba_16bba_odBoxOk 5
      ⟨99, 100, 16, 42, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_16bba_od5_4 :
    m7ba_16bba_odBoxOk 5
      ⟨100, 101, 16, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_16bba_od5_5 :
    m7ba_16bba_odBoxOk 5
      ⟨101, 102, 16, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_16bba_od5_6 :
    m7ba_16bba_odBoxOk 5
      ⟨204, 205, 32, 42, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_16bba_od5_7 :
    m7ba_16bba_odBoxOk 5
      ⟨205, 206, 32, 42, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_16bba_od5_8 :
    m7ba_16bba_odBoxOk 5
      ⟨206, 207, 32, 42, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_16bba_od5_9 :
    m7ba_16bba_odBoxOk 5
      ⟨207, 208, 32, 42, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_16bba_od5_10 :
    m7ba_16bba_odBoxOk 5
      ⟨208, 209, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_16bba_od5_11 :
    m7ba_16bba_odBoxOk 5
      ⟨209, 210, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_16bba_od5_12 :
    m7ba_16bba_odBoxOk 5
      ⟨210, 211, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_16bba_od5_13 :
    m7ba_16bba_odBoxOk 5
      ⟨211, 212, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_16bba_od5_14 :
    m7ba_16bba_odBoxOk 5
      ⟨212, 213, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_16bba_od5_15 :
    m7ba_16bba_odBoxOk 5
      ⟨213, 214, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_16bba_od5_16 :
    m7ba_16bba_odBoxOk 5
      ⟨214, 215, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_16bba_od5_17 :
    m7ba_16bba_odBoxOk 5
      ⟨215, 216, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_16bba_od5_18 :
    m7ba_16bba_odBoxOk 5
      ⟨216, 217, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_16bba_od5_19 :
    m7ba_16bba_odBoxOk 5
      ⟨217, 218, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_16bba_od5_20 :
    m7ba_16bba_odBoxOk 5
      ⟨218, 219, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_16bba_od5_21 :
    m7ba_16bba_odBoxOk 5
      ⟨219, 220, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_16bba_od5_22 :
    m7ba_16bba_odBoxOk 5
      ⟨220, 221, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_16bba_od5_23 :
    m7ba_16bba_odBoxOk 5
      ⟨221, 222, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_16bba_od5_24 :
    m7ba_16bba_odBoxOk 5
      ⟨222, 223, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_16bba_od5_25 :
    m7ba_16bba_odBoxOk 5
      ⟨223, 224, 32, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_16bba_od5_26 :
    m7ba_16bba_odBoxOk 5
      ⟨224, 225, 32, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_16bba_od5_27 :
    m7ba_16bba_odBoxOk 5
      ⟨450, 451, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_16bba_od5_28 :
    m7ba_16bba_odBoxOk 5
      ⟨451, 452, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_16bba_od5_29 :
    m7ba_16bba_odBoxOk 5
      ⟨452, 453, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_16bba_od5_30 :
    m7ba_16bba_odBoxOk 5
      ⟨453, 454, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_16bba_od5_31 :
    m7ba_16bba_odBoxOk 5
      ⟨454, 455, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_16bba_od5_32 :
    m7ba_16bba_odBoxOk 5
      ⟨455, 456, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_16bba_od5_33 :
    m7ba_16bba_odBoxOk 5
      ⟨456, 457, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_16bba_od5_34 :
    m7ba_16bba_odBoxOk 5
      ⟨457, 458, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_16bba_od5_35 :
    m7ba_16bba_odBoxOk 5
      ⟨458, 459, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_16bba_od5_36 :
    m7ba_16bba_odBoxOk 5
      ⟨459, 460, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_16bba_od5_37 :
    m7ba_16bba_odBoxOk 5
      ⟨460, 461, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_16bba_od5_38 :
    m7ba_16bba_odBoxOk 5
      ⟨461, 462, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_16bba_od5_39 :
    m7ba_16bba_odBoxOk 5
      ⟨462, 463, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_16bba_od5_40 :
    m7ba_16bba_odBoxOk 5
      ⟨463, 464, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_16bba_od5_41 :
    m7ba_16bba_odBoxOk 5
      ⟨464, 465, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_16bba_od5_42 :
    m7ba_16bba_odBoxOk 5
      ⟨465, 466, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_16bba_od5_43 :
    m7ba_16bba_odBoxOk 5
      ⟨233, 234, 32, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_16bba_od5_44 :
    m7ba_16bba_odBoxOk 5
      ⟨234, 235, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_16bba_od5_45 :
    m7ba_16bba_odBoxOk 5
      ⟨235, 236, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_16bba_od5_46 :
    m7ba_16bba_odBoxOk 5
      ⟨236, 237, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_16bba_od5_47 :
    m7ba_16bba_odBoxOk 5
      ⟨237, 238, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_16bba_od5_48 :
    m7ba_16bba_odBoxOk 5
      ⟨238, 239, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_16bba_od5_49 :
    m7ba_16bba_odBoxOk 5
      ⟨239, 240, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_16bba_od5_50 :
    m7ba_16bba_odBoxOk 5
      ⟨240, 241, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_16bba_od5_51 :
    m7ba_16bba_odBoxOk 5
      ⟨241, 243, 32, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_16bba_od5_52 :
    m7ba_16bba_odBoxOk 5
      ⟨243, 245, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_16bba_od5_53 :
    m7ba_16bba_odBoxOk 5
      ⟨245, 247, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_16bba_od5_54 :
    m7ba_16bba_odBoxOk 5
      ⟨247, 249, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_16bba_od5_55 :
    m7ba_16bba_odBoxOk 5
      ⟨249, 251, 32, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_16bba_od5_56 :
    m7ba_16bba_odBoxOk 5
      ⟨251, 253, 32, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_16bba_od5_57 :
    m7ba_16bba_odBoxOk 5
      ⟨253, 255, 32, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_16bba_od5_58 :
    m7ba_16bba_odBoxOk 5
      ⟨255, 257, 32, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_16bba_od5_59 :
    m7ba_16bba_odBoxOk 5
      ⟨257, 259, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_16bba_od5_60 :
    m7ba_16bba_odBoxOk 5
      ⟨259, 263, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_16bba_od5_61 :
    m7ba_16bba_odBoxOk 5
      ⟨263, 267, 32, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_16bba_od5_62 :
    m7ba_16bba_odBoxOk 5
      ⟨267, 271, 32, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_16bba_od5_63 :
    m7ba_16bba_odBoxOk 5
      ⟨271, 275, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_16bba_od5_64 :
    m7ba_16bba_odBoxOk 5
      ⟨275, 279, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_16bba_od5_65 :
    m7ba_16bba_odBoxOk 5
      ⟨279, 283, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_16bba_od5_66 :
    m7ba_16bba_odBoxOk 5
      ⟨283, 287, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_16bba_od5_67 :
    m7ba_16bba_odBoxOk 5
      ⟨287, 291, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_16bba_od5_68 :
    m7ba_16bba_odBoxOk 5
      ⟨291, 295, 32, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_16bba_od5_69 :
    m7ba_16bba_odBoxOk 5
      ⟨295, 299, 32, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_16bba_od5_70 :
    m7ba_16bba_odBoxOk 5
      ⟨299, 303, 32, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_16bba_od5_71 :
    m7ba_16bba_odBoxOk 5
      ⟨303, 311, 32, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_16bba_od5_72 :
    m7ba_16bba_odBoxOk 5
      ⟨311, 319, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_16bba_od5_73 :
    m7ba_16bba_odBoxOk 5
      ⟨319, 327, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_16bba_od5_74 :
    m7ba_16bba_odBoxOk 5
      ⟨327, 335, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_16bba_od5_75 :
    m7ba_16bba_odBoxOk 5
      ⟨335, 343, 32, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_16bba_od5_76 :
    m7ba_16bba_odBoxOk 5
      ⟨343, 351, 32, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_16bba_od5_77 :
    m7ba_16bba_odBoxOk 5
      ⟨351, 359, 32, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_16bba_od5_78 :
    m7ba_16bba_odBoxOk 5
      ⟨359, 367, 32, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_16bba_od5_79 :
    m7ba_16bba_odBoxOk 5
      ⟨367, 375, 32, 37, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_16bba_od5_80 :
    m7ba_16bba_odBoxOk 5
      ⟨375, 383, 32, 37, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_16bba_od5_81 :
    m7ba_16bba_odBoxOk 5
      ⟨383, 391, 32, 37, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_16bba_od5_82 :
    m7ba_16bba_odBoxOk 5
      ⟨391, 399, 32, 36, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_16bba_od5_83 :
    m7ba_16bba_odBoxOk 5
      ⟨399, 407, 32, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_16bba_od5_84 :
    m7ba_16bba_odBoxOk 5
      ⟨407, 415, 32, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_16bba_od5_85 :
    m7ba_16bba_odBoxOk 5
      ⟨415, 431, 32, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_16bba_od5_86 :
    m7ba_16bba_odBoxOk 5
      ⟨431, 447, 32, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_16bba_od5_87 :
    m7ba_16bba_odBoxOk 5
      ⟨447, 463, 32, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_16bba_od5_88 :
    m7ba_16bba_odBoxOk 5
      ⟨463, 479, 32, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_16bba_od5_89 :
    m7ba_16bba_odBoxOk 5
      ⟨479, 495, 32, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_16bba_od5_90 :
    m7ba_16bba_odBoxOk 5
      ⟨495, 511, 32, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_16bba_od5_91 :
    m7ba_16bba_odBoxOk 5
      ⟨511, 527, 32, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_16bba_od5_92 :
    m7ba_16bba_odBoxOk 5
      ⟨527, 543, 32, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_16bba_od5_93 :
    m7ba_16bba_odBoxOk 5
      ⟨543, 559, 32, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_16bba_od5_94 :
    m7ba_16bba_odBoxOk 5
      ⟨559, 575, 32, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_16bba_od5_95 :
    m7ba_16bba_odBoxOk 5
      ⟨575, 591, 32, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_16bba_od5_96 :
    m7ba_16bba_odBoxOk 5
      ⟨591, 607, 32, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_16bba_od5_97 :
    m7ba_16bba_odBoxOk 5
      ⟨607, 623, 32, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_16bba_od5_98 :
    m7ba_16bba_odBoxOk 5
      ⟨623, 655, 32, 29, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_16bba_od5_99 :
    m7ba_16bba_odBoxOk 5
      ⟨655, 687, 32, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_16bba_od5_100 :
    m7ba_16bba_odBoxOk 5
      ⟨687, 719, 32, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_16bba_od5_101 :
    m7ba_16bba_odBoxOk 5
      ⟨719, 751, 32, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_16bba_od5_102 :
    m7ba_16bba_odBoxOk 5
      ⟨751, 783, 32, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_16bba_od5_103 :
    m7ba_16bba_odBoxOk 5
      ⟨783, 815, 32, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_16bba_od5_104 :
    m7ba_16bba_odBoxOk 5
      ⟨815, 847, 32, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_16bba_od5_105 :
    m7ba_16bba_odBoxOk 5
      ⟨847, 879, 32, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_16bba_od5_106 :
    m7ba_16bba_odBoxOk 5
      ⟨879, 911, 32, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_16bba_od5_107 :
    m7ba_16bba_odBoxOk 5
      ⟨911, 943, 32, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_16bba_od5_108 :
    m7ba_16bba_odBoxOk 5
      ⟨943, 975, 32, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_16bba_od5_109 :
    m7ba_16bba_odBoxOk 5
      ⟨975, 1007, 32, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_16bba_od5_110 :
    m7ba_16bba_odBoxOk 5
      ⟨1007, 1039, 32, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_16bba_od5_111 :
    m7ba_16bba_odBoxOk 5
      ⟨1039, 1103, 32, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_16bba_od5_112 :
    m7ba_16bba_odBoxOk 5
      ⟨1103, 1167, 32, 14, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_16bba_od5_113 :
    m7ba_16bba_odBoxOk 5
      ⟨1167, 1231, 32, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_16bba_od5_114 :
    m7ba_16bba_odBoxOk 5
      ⟨1231, 1295, 32, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_16bba_od5_115 :
    m7ba_16bba_odBoxOk 5
      ⟨1295, 1359, 32, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_16bba_od5_116 :
    m7ba_16bba_odBoxOk 5
      ⟨1359, 1423, 32, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_16bba_od5_117 :
    m7ba_16bba_odBoxOk 5
      ⟨2846, 2959, 64, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_16bba_od5_118 :
    m7ba_16bba_odBoxOk 5
      ⟨2959, 3072, 64, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_16bba_od5_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7ba_16bba_pPos m7ba_16bba_pNeg m7ba_16bba_pPosCol m7ba_16bba_pNegCol
      2057 2060 5310 5315 4000 5
      48 1
      259 32 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7ba_16bba_pPos m7ba_16bba_pNeg m7ba_16bba_pPosCol m7ba_16bba_pNegCol
      2057 2060 5310 5315 4000 5
      48 1
      6 1 (m7ba_16bba_od5_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_16bba_od5_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_16bba_od5_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_16bba_od5_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_16bba_od5_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_16bba_od5_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_16bba_od5_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_16bba_od5_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_16bba_od5_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_16bba_od5_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_16bba_od5_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_16bba_od5_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_16bba_od5_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_16bba_od5_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_16bba_od5_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_16bba_od5_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_16bba_od5_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_16bba_od5_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_16bba_od5_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_16bba_od5_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_16bba_od5_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_16bba_od5_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_16bba_od5_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_16bba_od5_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_16bba_od5_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_16bba_od5_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_16bba_od5_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_16bba_od5_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_16bba_od5_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_16bba_od5_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_16bba_od5_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_16bba_od5_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_16bba_od5_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_16bba_od5_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_16bba_od5_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_16bba_od5_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_16bba_od5_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_16bba_od5_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_16bba_od5_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_16bba_od5_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_16bba_od5_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_16bba_od5_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_16bba_od5_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_16bba_od5_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_16bba_od5_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_16bba_od5_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_16bba_od5_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_16bba_od5_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_16bba_od5_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_16bba_od5_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_16bba_od5_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_16bba_od5_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_16bba_od5_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_16bba_od5_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_16bba_od5_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_16bba_od5_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_16bba_od5_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_16bba_od5_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_16bba_od5_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_16bba_od5_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_16bba_od5_59 <|
  hr
private theorem m7ba_16bba_od5_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7ba_16bba_pPos m7ba_16bba_pNeg m7ba_16bba_pPosCol m7ba_16bba_pNegCol
      2057 2060 5310 5315 4000 5
      48 1
      259 32 m7ba_16bba_od5_boxes_c1 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_16bba_od5_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_16bba_od5_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_16bba_od5_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_16bba_od5_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_16bba_od5_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_16bba_od5_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_16bba_od5_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_16bba_od5_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_16bba_od5_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_16bba_od5_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_16bba_od5_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_16bba_od5_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_16bba_od5_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_16bba_od5_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_16bba_od5_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_16bba_od5_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_16bba_od5_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_16bba_od5_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_16bba_od5_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_16bba_od5_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_16bba_od5_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_16bba_od5_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_16bba_od5_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_16bba_od5_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_16bba_od5_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_16bba_od5_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_16bba_od5_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_16bba_od5_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_16bba_od5_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_16bba_od5_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_16bba_od5_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_16bba_od5_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_16bba_od5_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_16bba_od5_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_16bba_od5_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_16bba_od5_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_16bba_od5_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_16bba_od5_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_16bba_od5_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_16bba_od5_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_16bba_od5_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_16bba_od5_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_16bba_od5_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_16bba_od5_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_16bba_od5_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_16bba_od5_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_16bba_od5_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_16bba_od5_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_16bba_od5_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_16bba_od5_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_16bba_od5_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_16bba_od5_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_16bba_od5_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_16bba_od5_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_16bba_od5_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_16bba_od5_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_16bba_od5_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_16bba_od5_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_16bba_od5_118 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m7ba_16bba_od5_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7ba_16bba_pPos m7ba_16bba_pNeg m7ba_16bba_pPosCol m7ba_16bba_pNegCol
      2057 2060 5310 5315 4000 5
      48 1
      6 1 m7ba_16bba_od5_boxes = true :=
  m7ba_16bba_od5_ok_s0 <|
  m7ba_16bba_od5_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
