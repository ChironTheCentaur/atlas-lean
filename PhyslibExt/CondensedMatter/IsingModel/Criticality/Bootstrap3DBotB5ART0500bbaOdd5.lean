/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB5ART0500bbaCore

/-!
# Mixed Odd Chunk 5 for `[0.51805,0.5184]x[1.382792,1.383146]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [5..5]` for `b5art5_00bba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b5art5_00bba_od5_0 :
    b5art5_00bba_odBoxOk 5
      ⟨96, 97, 16, 42, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od5_1 :
    b5art5_00bba_odBoxOk 5
      ⟨97, 98, 16, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od5_2 :
    b5art5_00bba_odBoxOk 5
      ⟨196, 197, 32, 42, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od5_3 :
    b5art5_00bba_odBoxOk 5
      ⟨197, 198, 32, 42, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od5_4 :
    b5art5_00bba_odBoxOk 5
      ⟨198, 199, 32, 42, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od5_5 :
    b5art5_00bba_odBoxOk 5
      ⟨199, 200, 32, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od5_6 :
    b5art5_00bba_odBoxOk 5
      ⟨200, 201, 32, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od5_7 :
    b5art5_00bba_odBoxOk 5
      ⟨201, 202, 32, 42, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od5_8 :
    b5art5_00bba_odBoxOk 5
      ⟨404, 405, 64, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od5_9 :
    b5art5_00bba_odBoxOk 5
      ⟨405, 406, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od5_10 :
    b5art5_00bba_odBoxOk 5
      ⟨406, 407, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od5_11 :
    b5art5_00bba_odBoxOk 5
      ⟨407, 408, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od5_12 :
    b5art5_00bba_odBoxOk 5
      ⟨408, 409, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od5_13 :
    b5art5_00bba_odBoxOk 5
      ⟨409, 410, 64, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od5_14 :
    b5art5_00bba_odBoxOk 5
      ⟨410, 411, 64, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od5_15 :
    b5art5_00bba_odBoxOk 5
      ⟨411, 412, 64, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od5_16 :
    b5art5_00bba_odBoxOk 5
      ⟨206, 207, 32, 42, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od5_17 :
    b5art5_00bba_odBoxOk 5
      ⟨207, 208, 32, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od5_18 :
    b5art5_00bba_odBoxOk 5
      ⟨416, 417, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od5_19 :
    b5art5_00bba_odBoxOk 5
      ⟨417, 419, 64, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od5_20 :
    b5art5_00bba_odBoxOk 5
      ⟨419, 421, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od5_21 :
    b5art5_00bba_odBoxOk 5
      ⟨421, 423, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od5_22 :
    b5art5_00bba_odBoxOk 5
      ⟨423, 425, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od5_23 :
    b5art5_00bba_odBoxOk 5
      ⟨425, 427, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od5_24 :
    b5art5_00bba_odBoxOk 5
      ⟨427, 429, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od5_25 :
    b5art5_00bba_odBoxOk 5
      ⟨429, 431, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od5_26 :
    b5art5_00bba_odBoxOk 5
      ⟨431, 433, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od5_27 :
    b5art5_00bba_odBoxOk 5
      ⟨433, 435, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od5_28 :
    b5art5_00bba_odBoxOk 5
      ⟨435, 437, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od5_29 :
    b5art5_00bba_odBoxOk 5
      ⟨437, 439, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od5_30 :
    b5art5_00bba_odBoxOk 5
      ⟨439, 441, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od5_31 :
    b5art5_00bba_odBoxOk 5
      ⟨441, 443, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od5_32 :
    b5art5_00bba_odBoxOk 5
      ⟨443, 444, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od5_33 :
    b5art5_00bba_odBoxOk 5
      ⟨444, 445, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od5_34 :
    b5art5_00bba_odBoxOk 5
      ⟨445, 446, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od5_35 :
    b5art5_00bba_odBoxOk 5
      ⟨446, 447, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od5_36 :
    b5art5_00bba_odBoxOk 5
      ⟨447, 448, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od5_37 :
    b5art5_00bba_odBoxOk 5
      ⟨448, 449, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od5_38 :
    b5art5_00bba_odBoxOk 5
      ⟨449, 450, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od5_39 :
    b5art5_00bba_odBoxOk 5
      ⟨450, 451, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od5_40 :
    b5art5_00bba_odBoxOk 5
      ⟨451, 452, 64, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od5_41 :
    b5art5_00bba_odBoxOk 5
      ⟨452, 453, 64, 41, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od5_42 :
    b5art5_00bba_odBoxOk 5
      ⟨906, 907, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od5_43 :
    b5art5_00bba_odBoxOk 5
      ⟨907, 908, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od5_44 :
    b5art5_00bba_odBoxOk 5
      ⟨908, 909, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od5_45 :
    b5art5_00bba_odBoxOk 5
      ⟨909, 910, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od5_46 :
    b5art5_00bba_odBoxOk 5
      ⟨910, 911, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od5_47 :
    b5art5_00bba_odBoxOk 5
      ⟨911, 912, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od5_48 :
    b5art5_00bba_odBoxOk 5
      ⟨912, 913, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od5_49 :
    b5art5_00bba_odBoxOk 5
      ⟨913, 914, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od5_50 :
    b5art5_00bba_odBoxOk 5
      ⟨914, 915, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od5_51 :
    b5art5_00bba_odBoxOk 5
      ⟨915, 916, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od5_52 :
    b5art5_00bba_odBoxOk 5
      ⟨916, 917, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od5_53 :
    b5art5_00bba_odBoxOk 5
      ⟨917, 918, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od5_54 :
    b5art5_00bba_odBoxOk 5
      ⟨459, 460, 64, 41, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od5_55 :
    b5art5_00bba_odBoxOk 5
      ⟨460, 461, 64, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od5_56 :
    b5art5_00bba_odBoxOk 5
      ⟨461, 462, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od5_57 :
    b5art5_00bba_odBoxOk 5
      ⟨462, 463, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od5_58 :
    b5art5_00bba_odBoxOk 5
      ⟨463, 464, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od5_59 :
    b5art5_00bba_odBoxOk 5
      ⟨464, 465, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od5_60 :
    b5art5_00bba_odBoxOk 5
      ⟨465, 466, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od5_61 :
    b5art5_00bba_odBoxOk 5
      ⟨233, 234, 32, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od5_62 :
    b5art5_00bba_odBoxOk 5
      ⟨234, 235, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od5_63 :
    b5art5_00bba_odBoxOk 5
      ⟨235, 236, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od5_64 :
    b5art5_00bba_odBoxOk 5
      ⟨236, 237, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od5_65 :
    b5art5_00bba_odBoxOk 5
      ⟨237, 238, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od5_66 :
    b5art5_00bba_odBoxOk 5
      ⟨238, 239, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od5_67 :
    b5art5_00bba_odBoxOk 5
      ⟨239, 240, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od5_68 :
    b5art5_00bba_odBoxOk 5
      ⟨120, 121, 16, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od5_69 :
    b5art5_00bba_odBoxOk 5
      ⟨121, 122, 16, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od5_70 :
    b5art5_00bba_odBoxOk 5
      ⟨122, 123, 16, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od5_71 :
    b5art5_00bba_odBoxOk 5
      ⟨123, 124, 16, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od5_72 :
    b5art5_00bba_odBoxOk 5
      ⟨124, 125, 16, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od5_73 :
    b5art5_00bba_odBoxOk 5
      ⟨125, 126, 16, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od5_74 :
    b5art5_00bba_odBoxOk 5
      ⟨126, 127, 16, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od5_75 :
    b5art5_00bba_odBoxOk 5
      ⟨127, 128, 16, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od5_76 :
    b5art5_00bba_odBoxOk 5
      ⟨64, 65, 8, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od5_77 :
    b5art5_00bba_odBoxOk 5
      ⟨65, 66, 8, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od5_78 :
    b5art5_00bba_odBoxOk 5
      ⟨66, 67, 8, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od5_79 :
    b5art5_00bba_odBoxOk 5
      ⟨67, 68, 8, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od5_80 :
    b5art5_00bba_odBoxOk 5
      ⟨68, 69, 8, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od5_81 :
    b5art5_00bba_odBoxOk 5
      ⟨69, 70, 8, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od5_82 :
    b5art5_00bba_odBoxOk 5
      ⟨70, 71, 8, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od5_83 :
    b5art5_00bba_odBoxOk 5
      ⟨71, 72, 8, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od5_84 :
    b5art5_00bba_odBoxOk 5
      ⟨72, 73, 8, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od5_85 :
    b5art5_00bba_odBoxOk 5
      ⟨73, 74, 8, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od5_86 :
    b5art5_00bba_odBoxOk 5
      ⟨37, 38, 4, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od5_87 :
    b5art5_00bba_odBoxOk 5
      ⟨38, 39, 4, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od5_88 :
    b5art5_00bba_odBoxOk 5
      ⟨39, 40, 4, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od5_89 :
    b5art5_00bba_odBoxOk 5
      ⟨40, 41, 4, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od5_90 :
    b5art5_00bba_odBoxOk 5
      ⟨41, 42, 4, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od5_91 :
    b5art5_00bba_odBoxOk 5
      ⟨42, 43, 4, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od5_92 :
    b5art5_00bba_odBoxOk 5
      ⟨43, 44, 4, 38, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od5_93 :
    b5art5_00bba_odBoxOk 5
      ⟨44, 45, 4, 37, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od5_94 :
    b5art5_00bba_odBoxOk 5
      ⟨45, 46, 4, 37, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od5_95 :
    b5art5_00bba_odBoxOk 5
      ⟨46, 47, 4, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od5_96 :
    b5art5_00bba_odBoxOk 5
      ⟨47, 48, 4, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od5_97 :
    b5art5_00bba_odBoxOk 5
      ⟨48, 49, 4, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od5_98 :
    b5art5_00bba_odBoxOk 5
      ⟨49, 50, 4, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od5_99 :
    b5art5_00bba_odBoxOk 5
      ⟨50, 51, 4, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od5_100 :
    b5art5_00bba_odBoxOk 5
      ⟨51, 52, 4, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od5_101 :
    b5art5_00bba_odBoxOk 5
      ⟨26, 27, 2, 35, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od5_102 :
    b5art5_00bba_odBoxOk 5
      ⟨27, 28, 2, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od5_103 :
    b5art5_00bba_odBoxOk 5
      ⟨28, 29, 2, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od5_104 :
    b5art5_00bba_odBoxOk 5
      ⟨29, 30, 2, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od5_105 :
    b5art5_00bba_odBoxOk 5
      ⟨30, 31, 2, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od5_106 :
    b5art5_00bba_odBoxOk 5
      ⟨31, 32, 2, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od5_107 :
    b5art5_00bba_odBoxOk 5
      ⟨32, 33, 2, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od5_108 :
    b5art5_00bba_odBoxOk 5
      ⟨33, 34, 2, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od5_109 :
    b5art5_00bba_odBoxOk 5
      ⟨34, 35, 2, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od5_110 :
    b5art5_00bba_odBoxOk 5
      ⟨35, 36, 2, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od5_111 :
    b5art5_00bba_odBoxOk 5
      ⟨18, 19, 1, 30, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od5_112 :
    b5art5_00bba_odBoxOk 5
      ⟨19, 20, 1, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od5_113 :
    b5art5_00bba_odBoxOk 5
      ⟨20, 21, 1, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od5_114 :
    b5art5_00bba_odBoxOk 5
      ⟨21, 22, 1, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od5_115 :
    b5art5_00bba_odBoxOk 5
      ⟨22, 23, 1, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od5_116 :
    b5art5_00bba_odBoxOk 5
      ⟨23, 24, 1, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od5_117 :
    b5art5_00bba_odBoxOk 5
      ⟨24, 25, 1, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od5_118 :
    b5art5_00bba_odBoxOk 5
      ⟨25, 26, 1, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od5_119 :
    b5art5_00bba_odBoxOk 5
      ⟨26, 28, 1, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od5_120 :
    b5art5_00bba_odBoxOk 5
      ⟨28, 30, 1, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od5_121 :
    b5art5_00bba_odBoxOk 5
      ⟨30, 32, 1, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od5_122 :
    b5art5_00bba_odBoxOk 5
      ⟨32, 34, 1, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od5_123 :
    b5art5_00bba_odBoxOk 5
      ⟨34, 36, 1, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od5_124 :
    b5art5_00bba_odBoxOk 5
      ⟨36, 38, 1, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od5_125 :
    b5art5_00bba_odBoxOk 5
      ⟨38, 40, 1, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od5_126 :
    b5art5_00bba_odBoxOk 5
      ⟨40, 44, 1, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od5_127 :
    b5art5_00bba_odBoxOk 5
      ⟨44, 48, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od5_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5art5_00bba_pPos b5art5_00bba_pNeg b5art5_00bba_pPosCol b5art5_00bba_pNegCol
      124332 124416 331870 331955 240000 5
      48 1
      465 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5art5_00bba_pPos b5art5_00bba_pNeg b5art5_00bba_pPosCol b5art5_00bba_pNegCol
      124332 124416 331870 331955 240000 5
      48 1
      6 1 (b5art5_00bba_od5_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od5_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od5_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od5_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od5_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od5_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od5_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od5_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od5_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od5_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od5_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od5_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od5_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od5_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od5_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od5_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od5_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od5_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od5_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od5_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od5_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od5_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od5_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od5_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od5_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od5_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od5_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od5_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od5_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od5_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od5_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od5_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od5_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od5_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od5_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od5_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od5_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od5_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od5_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od5_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od5_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od5_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od5_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od5_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od5_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od5_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od5_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od5_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od5_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od5_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od5_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od5_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od5_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od5_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od5_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od5_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od5_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od5_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od5_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od5_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od5_59 <|
  hr
private theorem b5art5_00bba_od5_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5art5_00bba_pPos b5art5_00bba_pNeg b5art5_00bba_pPosCol b5art5_00bba_pNegCol
      124332 124416 331870 331955 240000 5
      48 1
      28 1 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5art5_00bba_pPos b5art5_00bba_pNeg b5art5_00bba_pPosCol b5art5_00bba_pNegCol
      124332 124416 331870 331955 240000 5
      48 1
      465 64 (b5art5_00bba_od5_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od5_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od5_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od5_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od5_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od5_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od5_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od5_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od5_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od5_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od5_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od5_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od5_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od5_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od5_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od5_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od5_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od5_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od5_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od5_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od5_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od5_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od5_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od5_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od5_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od5_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od5_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od5_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od5_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od5_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od5_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od5_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od5_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od5_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od5_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od5_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od5_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od5_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od5_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od5_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od5_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od5_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od5_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od5_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od5_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od5_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od5_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od5_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od5_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od5_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od5_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od5_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od5_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od5_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od5_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od5_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od5_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od5_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od5_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od5_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od5_119 <|
  hr
private theorem b5art5_00bba_od5_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5art5_00bba_pPos b5art5_00bba_pNeg b5art5_00bba_pPosCol b5art5_00bba_pNegCol
      124332 124416 331870 331955 240000 5
      48 1
      28 1 b5art5_00bba_od5_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od5_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od5_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od5_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od5_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od5_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od5_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od5_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od5_127 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem b5art5_00bba_od5_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5art5_00bba_pPos b5art5_00bba_pNeg b5art5_00bba_pPosCol b5art5_00bba_pNegCol
      124332 124416 331870 331955 240000 5
      48 1
      6 1 b5art5_00bba_od5_boxes = true :=
  b5art5_00bba_od5_ok_s0 <|
  b5art5_00bba_od5_ok_s1 <|
  b5art5_00bba_od5_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
