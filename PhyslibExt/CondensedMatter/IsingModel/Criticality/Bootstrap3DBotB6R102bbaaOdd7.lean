/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R102bbaaCore

/-!
# Mixed Odd Chunk 7 for `[0.518225,0.518312]x[1.3965,1.39675]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [7..7]` for `b6r1_02bbaa` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b6r1_02bbaa_od7_0 :
    b6r1_02bbaa_odBoxOk 7
      ⟨128, 129, 16, 40, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od7_1 :
    b6r1_02bbaa_odBoxOk 7
      ⟨129, 130, 16, 40, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od7_2 :
    b6r1_02bbaa_odBoxOk 7
      ⟨130, 131, 16, 40, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od7_3 :
    b6r1_02bbaa_odBoxOk 7
      ⟨131, 132, 16, 40, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od7_4 :
    b6r1_02bbaa_odBoxOk 7
      ⟨132, 133, 16, 40, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od7_5 :
    b6r1_02bbaa_odBoxOk 7
      ⟨133, 134, 16, 40, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od7_6 :
    b6r1_02bbaa_odBoxOk 7
      ⟨134, 135, 16, 40, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od7_7 :
    b6r1_02bbaa_odBoxOk 7
      ⟨135, 136, 16, 40, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od7_8 :
    b6r1_02bbaa_odBoxOk 7
      ⟨272, 273, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od7_9 :
    b6r1_02bbaa_odBoxOk 7
      ⟨273, 274, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od7_10 :
    b6r1_02bbaa_odBoxOk 7
      ⟨274, 275, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od7_11 :
    b6r1_02bbaa_odBoxOk 7
      ⟨275, 276, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od7_12 :
    b6r1_02bbaa_odBoxOk 7
      ⟨276, 277, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od7_13 :
    b6r1_02bbaa_odBoxOk 7
      ⟨277, 278, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od7_14 :
    b6r1_02bbaa_odBoxOk 7
      ⟨278, 279, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od7_15 :
    b6r1_02bbaa_odBoxOk 7
      ⟨279, 280, 32, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od7_16 :
    b6r1_02bbaa_odBoxOk 7
      ⟨280, 281, 32, 40, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od7_17 :
    b6r1_02bbaa_odBoxOk 7
      ⟨562, 563, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od7_18 :
    b6r1_02bbaa_odBoxOk 7
      ⟨563, 564, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od7_19 :
    b6r1_02bbaa_odBoxOk 7
      ⟨564, 565, 64, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od7_20 :
    b6r1_02bbaa_odBoxOk 7
      ⟨565, 566, 64, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od7_21 :
    b6r1_02bbaa_odBoxOk 7
      ⟨1132, 1133, 128, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od7_22 :
    b6r1_02bbaa_odBoxOk 7
      ⟨1133, 1134, 128, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od7_23 :
    b6r1_02bbaa_odBoxOk 7
      ⟨1134, 1135, 128, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od7_24 :
    b6r1_02bbaa_odBoxOk 7
      ⟨1135, 1136, 128, 40, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od7_25 :
    b6r1_02bbaa_odBoxOk 7
      ⟨1136, 1137, 128, 40, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od7_26 :
    b6r1_02bbaa_odBoxOk 7
      ⟨1137, 1138, 128, 40, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od7_27 :
    b6r1_02bbaa_odBoxOk 7
      ⟨1138, 1139, 128, 40, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od7_28 :
    b6r1_02bbaa_odBoxOk 7
      ⟨1139, 1140, 128, 40, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od7_29 :
    b6r1_02bbaa_odBoxOk 7
      ⟨1140, 1141, 128, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od7_30 :
    b6r1_02bbaa_odBoxOk 7
      ⟨1141, 1142, 128, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od7_31 :
    b6r1_02bbaa_odBoxOk 7
      ⟨571, 572, 64, 40, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od7_32 :
    b6r1_02bbaa_odBoxOk 7
      ⟨572, 573, 64, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od7_33 :
    b6r1_02bbaa_odBoxOk 7
      ⟨573, 574, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od7_34 :
    b6r1_02bbaa_odBoxOk 7
      ⟨574, 575, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od7_35 :
    b6r1_02bbaa_odBoxOk 7
      ⟨575, 576, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od7_36 :
    b6r1_02bbaa_odBoxOk 7
      ⟨288, 289, 32, 39, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od7_37 :
    b6r1_02bbaa_odBoxOk 7
      ⟨289, 290, 32, 39, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od7_38 :
    b6r1_02bbaa_odBoxOk 7
      ⟨290, 291, 32, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od7_39 :
    b6r1_02bbaa_odBoxOk 7
      ⟨291, 292, 32, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od7_40 :
    b6r1_02bbaa_odBoxOk 7
      ⟨292, 293, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od7_41 :
    b6r1_02bbaa_odBoxOk 7
      ⟨293, 294, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od7_42 :
    b6r1_02bbaa_odBoxOk 7
      ⟨147, 148, 16, 39, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od7_43 :
    b6r1_02bbaa_odBoxOk 7
      ⟨148, 149, 16, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od7_44 :
    b6r1_02bbaa_odBoxOk 7
      ⟨149, 150, 16, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od7_45 :
    b6r1_02bbaa_odBoxOk 7
      ⟨150, 151, 16, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od7_46 :
    b6r1_02bbaa_odBoxOk 7
      ⟨151, 152, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od7_47 :
    b6r1_02bbaa_odBoxOk 7
      ⟨152, 153, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od7_48 :
    b6r1_02bbaa_odBoxOk 7
      ⟨153, 154, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od7_49 :
    b6r1_02bbaa_odBoxOk 7
      ⟨154, 155, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od7_50 :
    b6r1_02bbaa_odBoxOk 7
      ⟨155, 156, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od7_51 :
    b6r1_02bbaa_odBoxOk 7
      ⟨78, 79, 8, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od7_52 :
    b6r1_02bbaa_odBoxOk 7
      ⟨79, 80, 8, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od7_53 :
    b6r1_02bbaa_odBoxOk 7
      ⟨80, 81, 8, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od7_54 :
    b6r1_02bbaa_odBoxOk 7
      ⟨81, 82, 8, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od7_55 :
    b6r1_02bbaa_odBoxOk 7
      ⟨82, 83, 8, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od7_56 :
    b6r1_02bbaa_odBoxOk 7
      ⟨83, 84, 8, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od7_57 :
    b6r1_02bbaa_odBoxOk 7
      ⟨84, 85, 8, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od7_58 :
    b6r1_02bbaa_odBoxOk 7
      ⟨85, 86, 8, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od7_59 :
    b6r1_02bbaa_odBoxOk 7
      ⟨86, 87, 8, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od7_60 :
    b6r1_02bbaa_odBoxOk 7
      ⟨87, 88, 8, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od7_61 :
    b6r1_02bbaa_odBoxOk 7
      ⟨88, 89, 8, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od7_62 :
    b6r1_02bbaa_odBoxOk 7
      ⟨89, 90, 8, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od7_63 :
    b6r1_02bbaa_odBoxOk 7
      ⟨90, 91, 8, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od7_64 :
    b6r1_02bbaa_odBoxOk 7
      ⟨91, 92, 8, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od7_65 :
    b6r1_02bbaa_odBoxOk 7
      ⟨92, 93, 8, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od7_66 :
    b6r1_02bbaa_odBoxOk 7
      ⟨93, 94, 8, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od7_67 :
    b6r1_02bbaa_odBoxOk 7
      ⟨47, 48, 4, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od7_68 :
    b6r1_02bbaa_odBoxOk 7
      ⟨48, 49, 4, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od7_69 :
    b6r1_02bbaa_odBoxOk 7
      ⟨49, 50, 4, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od7_70 :
    b6r1_02bbaa_odBoxOk 7
      ⟨50, 51, 4, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od7_71 :
    b6r1_02bbaa_odBoxOk 7
      ⟨51, 52, 4, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od7_72 :
    b6r1_02bbaa_odBoxOk 7
      ⟨52, 53, 4, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od7_73 :
    b6r1_02bbaa_odBoxOk 7
      ⟨53, 54, 4, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od7_74 :
    b6r1_02bbaa_odBoxOk 7
      ⟨54, 55, 4, 35, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od7_75 :
    b6r1_02bbaa_odBoxOk 7
      ⟨55, 56, 4, 35, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od7_76 :
    b6r1_02bbaa_odBoxOk 7
      ⟨56, 57, 4, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od7_77 :
    b6r1_02bbaa_odBoxOk 7
      ⟨57, 58, 4, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od7_78 :
    b6r1_02bbaa_odBoxOk 7
      ⟨58, 59, 4, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od7_79 :
    b6r1_02bbaa_odBoxOk 7
      ⟨59, 60, 4, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od7_80 :
    b6r1_02bbaa_odBoxOk 7
      ⟨60, 61, 4, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od7_81 :
    b6r1_02bbaa_odBoxOk 7
      ⟨61, 62, 4, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od7_82 :
    b6r1_02bbaa_odBoxOk 7
      ⟨62, 63, 4, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od7_83 :
    b6r1_02bbaa_odBoxOk 7
      ⟨63, 64, 4, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od7_84 :
    b6r1_02bbaa_odBoxOk 7
      ⟨64, 65, 4, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od7_85 :
    b6r1_02bbaa_odBoxOk 7
      ⟨65, 66, 4, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od7_86 :
    b6r1_02bbaa_odBoxOk 7
      ⟨66, 67, 4, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od7_87 :
    b6r1_02bbaa_odBoxOk 7
      ⟨67, 68, 4, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od7_88 :
    b6r1_02bbaa_odBoxOk 7
      ⟨68, 69, 4, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od7_89 :
    b6r1_02bbaa_odBoxOk 7
      ⟨69, 70, 4, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od7_90 :
    b6r1_02bbaa_odBoxOk 7
      ⟨70, 71, 4, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od7_91 :
    b6r1_02bbaa_odBoxOk 7
      ⟨71, 72, 4, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od7_92 :
    b6r1_02bbaa_odBoxOk 7
      ⟨72, 73, 4, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od7_93 :
    b6r1_02bbaa_odBoxOk 7
      ⟨73, 74, 4, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od7_94 :
    b6r1_02bbaa_odBoxOk 7
      ⟨74, 75, 4, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od7_95 :
    b6r1_02bbaa_odBoxOk 7
      ⟨75, 77, 4, 30, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od7_96 :
    b6r1_02bbaa_odBoxOk 7
      ⟨77, 79, 4, 29, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od7_97 :
    b6r1_02bbaa_odBoxOk 7
      ⟨79, 81, 4, 29, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od7_98 :
    b6r1_02bbaa_odBoxOk 7
      ⟨81, 83, 4, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od7_99 :
    b6r1_02bbaa_odBoxOk 7
      ⟨83, 85, 4, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od7_100 :
    b6r1_02bbaa_odBoxOk 7
      ⟨85, 87, 4, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od7_101 :
    b6r1_02bbaa_odBoxOk 7
      ⟨87, 89, 4, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od7_102 :
    b6r1_02bbaa_odBoxOk 7
      ⟨89, 91, 4, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od7_103 :
    b6r1_02bbaa_odBoxOk 7
      ⟨91, 93, 4, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od7_104 :
    b6r1_02bbaa_odBoxOk 7
      ⟨93, 95, 4, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od7_105 :
    b6r1_02bbaa_odBoxOk 7
      ⟨95, 97, 4, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od7_106 :
    b6r1_02bbaa_odBoxOk 7
      ⟨97, 99, 4, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od7_107 :
    b6r1_02bbaa_odBoxOk 7
      ⟨99, 101, 4, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od7_108 :
    b6r1_02bbaa_odBoxOk 7
      ⟨101, 103, 4, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od7_109 :
    b6r1_02bbaa_odBoxOk 7
      ⟨103, 105, 4, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od7_110 :
    b6r1_02bbaa_odBoxOk 7
      ⟨105, 107, 4, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od7_111 :
    b6r1_02bbaa_odBoxOk 7
      ⟨107, 109, 4, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od7_112 :
    b6r1_02bbaa_odBoxOk 7
      ⟨109, 111, 4, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od7_113 :
    b6r1_02bbaa_odBoxOk 7
      ⟨111, 113, 4, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od7_114 :
    b6r1_02bbaa_odBoxOk 7
      ⟨113, 117, 4, 20, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od7_115 :
    b6r1_02bbaa_odBoxOk 7
      ⟨117, 121, 4, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od7_116 :
    b6r1_02bbaa_odBoxOk 7
      ⟨121, 125, 4, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od7_117 :
    b6r1_02bbaa_odBoxOk 7
      ⟨125, 129, 4, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od7_118 :
    b6r1_02bbaa_odBoxOk 7
      ⟨129, 133, 4, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od7_119 :
    b6r1_02bbaa_odBoxOk 7
      ⟨133, 137, 4, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od7_120 :
    b6r1_02bbaa_odBoxOk 7
      ⟨137, 141, 4, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od7_121 :
    b6r1_02bbaa_odBoxOk 7
      ⟨141, 145, 4, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od7_122 :
    b6r1_02bbaa_odBoxOk 7
      ⟨145, 149, 4, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od7_123 :
    b6r1_02bbaa_odBoxOk 7
      ⟨149, 153, 4, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od7_124 :
    b6r1_02bbaa_odBoxOk 7
      ⟨153, 157, 4, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od7_125 :
    b6r1_02bbaa_odBoxOk 7
      ⟨157, 161, 4, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od7_126 :
    b6r1_02bbaa_odBoxOk 7
      ⟨161, 165, 4, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od7_127 :
    b6r1_02bbaa_odBoxOk 7
      ⟨165, 169, 4, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od7_128 :
    b6r1_02bbaa_odBoxOk 7
      ⟨169, 173, 4, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od7_129 :
    b6r1_02bbaa_odBoxOk 7
      ⟨173, 177, 4, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od7_130 :
    b6r1_02bbaa_odBoxOk 7
      ⟨177, 181, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od7_131 :
    b6r1_02bbaa_odBoxOk 7
      ⟨181, 185, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od7_132 :
    b6r1_02bbaa_odBoxOk 7
      ⟨185, 192, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od7_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r1_02bbaa_pPos b6r1_02bbaa_pNeg b6r1_02bbaa_pPosCol b6r1_02bbaa_pNegCol
      41458 41465 111720 111740 80000 7
      48 1
      87 8 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r1_02bbaa_pPos b6r1_02bbaa_pNeg b6r1_02bbaa_pPosCol b6r1_02bbaa_pNegCol
      41458 41465 111720 111740 80000 7
      48 1
      8 1 (b6r1_02bbaa_od7_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od7_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od7_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od7_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od7_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od7_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od7_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od7_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od7_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od7_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od7_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od7_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od7_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od7_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od7_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od7_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od7_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od7_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od7_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od7_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od7_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od7_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od7_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od7_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od7_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od7_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od7_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od7_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od7_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od7_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od7_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od7_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od7_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od7_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od7_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od7_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od7_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od7_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od7_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od7_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od7_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od7_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od7_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od7_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od7_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od7_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od7_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od7_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od7_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od7_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od7_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od7_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od7_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od7_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od7_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od7_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od7_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od7_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od7_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od7_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od7_59 <|
  hr
private theorem b6r1_02bbaa_od7_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r1_02bbaa_pPos b6r1_02bbaa_pNeg b6r1_02bbaa_pPosCol b6r1_02bbaa_pNegCol
      41458 41465 111720 111740 80000 7
      48 1
      137 4 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r1_02bbaa_pPos b6r1_02bbaa_pNeg b6r1_02bbaa_pPosCol b6r1_02bbaa_pNegCol
      41458 41465 111720 111740 80000 7
      48 1
      87 8 (b6r1_02bbaa_od7_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od7_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od7_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od7_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od7_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od7_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od7_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od7_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od7_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od7_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od7_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od7_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od7_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od7_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od7_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od7_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od7_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od7_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od7_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od7_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od7_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od7_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od7_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od7_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od7_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od7_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od7_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od7_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od7_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od7_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od7_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od7_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od7_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od7_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od7_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od7_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od7_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od7_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od7_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od7_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od7_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od7_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od7_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od7_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od7_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od7_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od7_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od7_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od7_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od7_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od7_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od7_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od7_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od7_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od7_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od7_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od7_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od7_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od7_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od7_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od7_119 <|
  hr
private theorem b6r1_02bbaa_od7_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r1_02bbaa_pPos b6r1_02bbaa_pNeg b6r1_02bbaa_pPosCol b6r1_02bbaa_pNegCol
      41458 41465 111720 111740 80000 7
      48 1
      137 4 b6r1_02bbaa_od7_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od7_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od7_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od7_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od7_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od7_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od7_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od7_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od7_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od7_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od7_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od7_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od7_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od7_132 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem b6r1_02bbaa_od7_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r1_02bbaa_pPos b6r1_02bbaa_pNeg b6r1_02bbaa_pPosCol b6r1_02bbaa_pNegCol
      41458 41465 111720 111740 80000 7
      48 1
      8 1 b6r1_02bbaa_od7_boxes = true :=
  b6r1_02bbaa_od7_ok_s0 <|
  b6r1_02bbaa_od7_ok_s1 <|
  b6r1_02bbaa_od7_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
