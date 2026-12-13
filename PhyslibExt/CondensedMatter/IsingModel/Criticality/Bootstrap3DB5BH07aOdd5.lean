/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DB5BH07aCore

/-!
# Mixed Odd Chunk 5 for `[0.5177,0.51805]x[1.390688,1.3915]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [5..5]` for `b5bh_07a` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b5bh_07a_od5_0 :
    b5bh_07a_odBoxOk 5
      ⟨96, 97, 16, 42, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od5_1 :
    b5bh_07a_odBoxOk 5
      ⟨97, 98, 16, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od5_2 :
    b5bh_07a_odBoxOk 5
      ⟨196, 197, 32, 42, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od5_3 :
    b5bh_07a_odBoxOk 5
      ⟨197, 198, 32, 42, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od5_4 :
    b5bh_07a_odBoxOk 5
      ⟨198, 199, 32, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od5_5 :
    b5bh_07a_odBoxOk 5
      ⟨199, 200, 32, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od5_6 :
    b5bh_07a_odBoxOk 5
      ⟨200, 201, 32, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od5_7 :
    b5bh_07a_odBoxOk 5
      ⟨201, 202, 32, 42, 14, 4, true⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od5_8 :
    b5bh_07a_odBoxOk 5
      ⟨404, 405, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od5_9 :
    b5bh_07a_odBoxOk 5
      ⟨405, 406, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od5_10 :
    b5bh_07a_odBoxOk 5
      ⟨406, 407, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od5_11 :
    b5bh_07a_odBoxOk 5
      ⟨407, 408, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od5_12 :
    b5bh_07a_odBoxOk 5
      ⟨408, 409, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od5_13 :
    b5bh_07a_odBoxOk 5
      ⟨409, 410, 64, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od5_14 :
    b5bh_07a_odBoxOk 5
      ⟨410, 411, 64, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od5_15 :
    b5bh_07a_odBoxOk 5
      ⟨411, 412, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od5_16 :
    b5bh_07a_odBoxOk 5
      ⟨412, 413, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od5_17 :
    b5bh_07a_odBoxOk 5
      ⟨413, 414, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od5_18 :
    b5bh_07a_odBoxOk 5
      ⟨414, 415, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od5_19 :
    b5bh_07a_odBoxOk 5
      ⟨415, 416, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od5_20 :
    b5bh_07a_odBoxOk 5
      ⟨416, 417, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od5_21 :
    b5bh_07a_odBoxOk 5
      ⟨417, 418, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od5_22 :
    b5bh_07a_odBoxOk 5
      ⟨418, 419, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od5_23 :
    b5bh_07a_odBoxOk 5
      ⟨419, 420, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od5_24 :
    b5bh_07a_odBoxOk 5
      ⟨420, 421, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od5_25 :
    b5bh_07a_odBoxOk 5
      ⟨421, 422, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od5_26 :
    b5bh_07a_odBoxOk 5
      ⟨422, 423, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od5_27 :
    b5bh_07a_odBoxOk 5
      ⟨423, 424, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od5_28 :
    b5bh_07a_odBoxOk 5
      ⟨424, 425, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od5_29 :
    b5bh_07a_odBoxOk 5
      ⟨425, 426, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od5_30 :
    b5bh_07a_odBoxOk 5
      ⟨426, 427, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od5_31 :
    b5bh_07a_odBoxOk 5
      ⟨427, 428, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od5_32 :
    b5bh_07a_odBoxOk 5
      ⟨428, 429, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od5_33 :
    b5bh_07a_odBoxOk 5
      ⟨429, 430, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od5_34 :
    b5bh_07a_odBoxOk 5
      ⟨430, 431, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od5_35 :
    b5bh_07a_odBoxOk 5
      ⟨431, 432, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od5_36 :
    b5bh_07a_odBoxOk 5
      ⟨432, 433, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od5_37 :
    b5bh_07a_odBoxOk 5
      ⟨433, 434, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od5_38 :
    b5bh_07a_odBoxOk 5
      ⟨434, 435, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od5_39 :
    b5bh_07a_odBoxOk 5
      ⟨435, 436, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od5_40 :
    b5bh_07a_odBoxOk 5
      ⟨436, 437, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od5_41 :
    b5bh_07a_odBoxOk 5
      ⟨437, 438, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od5_42 :
    b5bh_07a_odBoxOk 5
      ⟨438, 439, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od5_43 :
    b5bh_07a_odBoxOk 5
      ⟨439, 440, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od5_44 :
    b5bh_07a_odBoxOk 5
      ⟨440, 441, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od5_45 :
    b5bh_07a_odBoxOk 5
      ⟨441, 442, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od5_46 :
    b5bh_07a_odBoxOk 5
      ⟨442, 443, 64, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od5_47 :
    b5bh_07a_odBoxOk 5
      ⟨886, 887, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od5_48 :
    b5bh_07a_odBoxOk 5
      ⟨887, 888, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od5_49 :
    b5bh_07a_odBoxOk 5
      ⟨888, 889, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od5_50 :
    b5bh_07a_odBoxOk 5
      ⟨889, 890, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od5_51 :
    b5bh_07a_odBoxOk 5
      ⟨890, 891, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od5_52 :
    b5bh_07a_odBoxOk 5
      ⟨891, 892, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od5_53 :
    b5bh_07a_odBoxOk 5
      ⟨892, 893, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od5_54 :
    b5bh_07a_odBoxOk 5
      ⟨893, 894, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od5_55 :
    b5bh_07a_odBoxOk 5
      ⟨894, 895, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od5_56 :
    b5bh_07a_odBoxOk 5
      ⟨895, 896, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od5_57 :
    b5bh_07a_odBoxOk 5
      ⟨448, 449, 64, 41, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od5_58 :
    b5bh_07a_odBoxOk 5
      ⟨449, 450, 64, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od5_59 :
    b5bh_07a_odBoxOk 5
      ⟨450, 451, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od5_60 :
    b5bh_07a_odBoxOk 5
      ⟨451, 452, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od5_61 :
    b5bh_07a_odBoxOk 5
      ⟨452, 453, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od5_62 :
    b5bh_07a_odBoxOk 5
      ⟨453, 454, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od5_63 :
    b5bh_07a_odBoxOk 5
      ⟨454, 455, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od5_64 :
    b5bh_07a_odBoxOk 5
      ⟨455, 456, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od5_65 :
    b5bh_07a_odBoxOk 5
      ⟨228, 229, 32, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od5_66 :
    b5bh_07a_odBoxOk 5
      ⟨229, 230, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od5_67 :
    b5bh_07a_odBoxOk 5
      ⟨230, 231, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od5_68 :
    b5bh_07a_odBoxOk 5
      ⟨231, 232, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od5_69 :
    b5bh_07a_odBoxOk 5
      ⟨232, 233, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od5_70 :
    b5bh_07a_odBoxOk 5
      ⟨233, 234, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od5_71 :
    b5bh_07a_odBoxOk 5
      ⟨234, 235, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od5_72 :
    b5bh_07a_odBoxOk 5
      ⟨235, 236, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od5_73 :
    b5bh_07a_odBoxOk 5
      ⟨118, 119, 16, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od5_74 :
    b5bh_07a_odBoxOk 5
      ⟨119, 120, 16, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od5_75 :
    b5bh_07a_odBoxOk 5
      ⟨120, 121, 16, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od5_76 :
    b5bh_07a_odBoxOk 5
      ⟨121, 122, 16, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od5_77 :
    b5bh_07a_odBoxOk 5
      ⟨122, 123, 16, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od5_78 :
    b5bh_07a_odBoxOk 5
      ⟨123, 124, 16, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od5_79 :
    b5bh_07a_odBoxOk 5
      ⟨124, 125, 16, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od5_80 :
    b5bh_07a_odBoxOk 5
      ⟨125, 126, 16, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od5_81 :
    b5bh_07a_odBoxOk 5
      ⟨63, 64, 8, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od5_82 :
    b5bh_07a_odBoxOk 5
      ⟨64, 65, 8, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od5_83 :
    b5bh_07a_odBoxOk 5
      ⟨65, 66, 8, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od5_84 :
    b5bh_07a_odBoxOk 5
      ⟨66, 67, 8, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od5_85 :
    b5bh_07a_odBoxOk 5
      ⟨67, 68, 8, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od5_86 :
    b5bh_07a_odBoxOk 5
      ⟨68, 69, 8, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od5_87 :
    b5bh_07a_odBoxOk 5
      ⟨69, 70, 8, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od5_88 :
    b5bh_07a_odBoxOk 5
      ⟨70, 71, 8, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od5_89 :
    b5bh_07a_odBoxOk 5
      ⟨71, 72, 8, 40, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od5_90 :
    b5bh_07a_odBoxOk 5
      ⟨72, 73, 8, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od5_91 :
    b5bh_07a_odBoxOk 5
      ⟨73, 75, 8, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od5_92 :
    b5bh_07a_odBoxOk 5
      ⟨75, 77, 8, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od5_93 :
    b5bh_07a_odBoxOk 5
      ⟨77, 79, 8, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od5_94 :
    b5bh_07a_odBoxOk 5
      ⟨79, 81, 8, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od5_95 :
    b5bh_07a_odBoxOk 5
      ⟨81, 83, 8, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od5_96 :
    b5bh_07a_odBoxOk 5
      ⟨83, 85, 8, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od5_97 :
    b5bh_07a_odBoxOk 5
      ⟨85, 87, 8, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od5_98 :
    b5bh_07a_odBoxOk 5
      ⟨87, 89, 8, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od5_99 :
    b5bh_07a_odBoxOk 5
      ⟨89, 91, 8, 37, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od5_100 :
    b5bh_07a_odBoxOk 5
      ⟨91, 93, 8, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od5_101 :
    b5bh_07a_odBoxOk 5
      ⟨93, 95, 8, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od5_102 :
    b5bh_07a_odBoxOk 5
      ⟨95, 97, 8, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od5_103 :
    b5bh_07a_odBoxOk 5
      ⟨97, 99, 8, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od5_104 :
    b5bh_07a_odBoxOk 5
      ⟨99, 101, 8, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od5_105 :
    b5bh_07a_odBoxOk 5
      ⟨101, 103, 8, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od5_106 :
    b5bh_07a_odBoxOk 5
      ⟨103, 107, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od5_107 :
    b5bh_07a_odBoxOk 5
      ⟨107, 111, 8, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od5_108 :
    b5bh_07a_odBoxOk 5
      ⟨111, 115, 8, 35, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od5_109 :
    b5bh_07a_odBoxOk 5
      ⟨115, 119, 8, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od5_110 :
    b5bh_07a_odBoxOk 5
      ⟨119, 123, 8, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od5_111 :
    b5bh_07a_odBoxOk 5
      ⟨123, 127, 8, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od5_112 :
    b5bh_07a_odBoxOk 5
      ⟨127, 131, 8, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od5_113 :
    b5bh_07a_odBoxOk 5
      ⟨131, 135, 8, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od5_114 :
    b5bh_07a_odBoxOk 5
      ⟨135, 139, 8, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od5_115 :
    b5bh_07a_odBoxOk 5
      ⟨139, 143, 8, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od5_116 :
    b5bh_07a_odBoxOk 5
      ⟨143, 147, 8, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od5_117 :
    b5bh_07a_odBoxOk 5
      ⟨147, 151, 8, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od5_118 :
    b5bh_07a_odBoxOk 5
      ⟨151, 155, 8, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od5_119 :
    b5bh_07a_odBoxOk 5
      ⟨155, 159, 8, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od5_120 :
    b5bh_07a_odBoxOk 5
      ⟨159, 167, 8, 29, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od5_121 :
    b5bh_07a_odBoxOk 5
      ⟨167, 175, 8, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od5_122 :
    b5bh_07a_odBoxOk 5
      ⟨175, 183, 8, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od5_123 :
    b5bh_07a_odBoxOk 5
      ⟨183, 191, 8, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od5_124 :
    b5bh_07a_odBoxOk 5
      ⟨191, 199, 8, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od5_125 :
    b5bh_07a_odBoxOk 5
      ⟨199, 207, 8, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od5_126 :
    b5bh_07a_odBoxOk 5
      ⟨207, 215, 8, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od5_127 :
    b5bh_07a_odBoxOk 5
      ⟨215, 223, 8, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od5_128 :
    b5bh_07a_odBoxOk 5
      ⟨223, 231, 8, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od5_129 :
    b5bh_07a_odBoxOk 5
      ⟨231, 239, 8, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od5_130 :
    b5bh_07a_odBoxOk 5
      ⟨239, 255, 8, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od5_131 :
    b5bh_07a_odBoxOk 5
      ⟨255, 271, 8, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od5_132 :
    b5bh_07a_odBoxOk 5
      ⟨271, 287, 8, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od5_133 :
    b5bh_07a_odBoxOk 5
      ⟨287, 303, 8, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od5_134 :
    b5bh_07a_odBoxOk 5
      ⟨303, 319, 8, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od5_135 :
    b5bh_07a_odBoxOk 5
      ⟨319, 335, 8, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od5_136 :
    b5bh_07a_odBoxOk 5
      ⟨335, 351, 8, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od5_137 :
    b5bh_07a_odBoxOk 5
      ⟨351, 367, 8, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od5_138 :
    b5bh_07a_odBoxOk 5
      ⟨367, 384, 8, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od5_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bh_07a_pPos b5bh_07a_pNeg b5bh_07a_pPosCol b5bh_07a_pNegCol
      41416 41444 111255 111320 80000 5
      48 1
      451 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bh_07a_pPos b5bh_07a_pNeg b5bh_07a_pPosCol b5bh_07a_pNegCol
      41416 41444 111255 111320 80000 5
      48 1
      6 1 (b5bh_07a_od5_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od5_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od5_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od5_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od5_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od5_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od5_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od5_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od5_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od5_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od5_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od5_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od5_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od5_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od5_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od5_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od5_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od5_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od5_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od5_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od5_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od5_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od5_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od5_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od5_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od5_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od5_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od5_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od5_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od5_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od5_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od5_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od5_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od5_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od5_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od5_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od5_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od5_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od5_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od5_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od5_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od5_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od5_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od5_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od5_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od5_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od5_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od5_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od5_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od5_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od5_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od5_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od5_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od5_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od5_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od5_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od5_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od5_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od5_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od5_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od5_59 <|
  hr
private theorem b5bh_07a_od5_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bh_07a_pPos b5bh_07a_pNeg b5bh_07a_pPosCol b5bh_07a_pNegCol
      41416 41444 111255 111320 80000 5
      48 1
      159 8 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bh_07a_pPos b5bh_07a_pNeg b5bh_07a_pPosCol b5bh_07a_pNegCol
      41416 41444 111255 111320 80000 5
      48 1
      451 64 (b5bh_07a_od5_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od5_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od5_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od5_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od5_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od5_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od5_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od5_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od5_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od5_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od5_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od5_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od5_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od5_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od5_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od5_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od5_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od5_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od5_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od5_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od5_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od5_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od5_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od5_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od5_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od5_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od5_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od5_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od5_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od5_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od5_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od5_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od5_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od5_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od5_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od5_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od5_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od5_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od5_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od5_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od5_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od5_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od5_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od5_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od5_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od5_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od5_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od5_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od5_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od5_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od5_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od5_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od5_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od5_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od5_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od5_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od5_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od5_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od5_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od5_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od5_119 <|
  hr
private theorem b5bh_07a_od5_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bh_07a_pPos b5bh_07a_pNeg b5bh_07a_pPosCol b5bh_07a_pNegCol
      41416 41444 111255 111320 80000 5
      48 1
      159 8 b5bh_07a_od5_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od5_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od5_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od5_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od5_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od5_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od5_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od5_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od5_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od5_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od5_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od5_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od5_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od5_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od5_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od5_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od5_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od5_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od5_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od5_138 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem b5bh_07a_od5_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bh_07a_pPos b5bh_07a_pNeg b5bh_07a_pPosCol b5bh_07a_pNegCol
      41416 41444 111255 111320 80000 5
      48 1
      6 1 b5bh_07a_od5_boxes = true :=
  b5bh_07a_od5_ok_s0 <|
  b5bh_07a_od5_ok_s1 <|
  b5bh_07a_od5_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
