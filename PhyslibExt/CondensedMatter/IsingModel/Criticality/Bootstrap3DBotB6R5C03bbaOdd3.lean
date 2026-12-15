/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R5C03bbaCore

/-!
# Mixed Odd Chunk 3 for `[0.517613,0.5177]x[1.3992,1.3993]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [3..3]` for `b6r5c_03bba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b6r5c_03bba_od3_0 :
    b6r5c_03bba_odBoxOk 3
      ⟨128, 129, 32, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_od3_1 :
    b6r5c_03bba_odBoxOk 3
      ⟨129, 130, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_od3_2 :
    b6r5c_03bba_odBoxOk 3
      ⟨130, 131, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_od3_3 :
    b6r5c_03bba_odBoxOk 3
      ⟨131, 132, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_od3_4 :
    b6r5c_03bba_odBoxOk 3
      ⟨66, 67, 16, 44, 14, 4, true⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_od3_5 :
    b6r5c_03bba_odBoxOk 3
      ⟨134, 135, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_od3_6 :
    b6r5c_03bba_odBoxOk 3
      ⟨135, 136, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_od3_7 :
    b6r5c_03bba_odBoxOk 3
      ⟨136, 137, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_od3_8 :
    b6r5c_03bba_odBoxOk 3
      ⟨137, 138, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_od3_9 :
    b6r5c_03bba_odBoxOk 3
      ⟨138, 139, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_od3_10 :
    b6r5c_03bba_odBoxOk 3
      ⟨139, 140, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_od3_11 :
    b6r5c_03bba_odBoxOk 3
      ⟨140, 141, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_od3_12 :
    b6r5c_03bba_odBoxOk 3
      ⟨141, 142, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_od3_13 :
    b6r5c_03bba_odBoxOk 3
      ⟨142, 143, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_od3_14 :
    b6r5c_03bba_odBoxOk 3
      ⟨143, 144, 32, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_od3_15 :
    b6r5c_03bba_odBoxOk 3
      ⟨288, 289, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_od3_16 :
    b6r5c_03bba_odBoxOk 3
      ⟨289, 290, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_od3_17 :
    b6r5c_03bba_odBoxOk 3
      ⟨580, 581, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_od3_18 :
    b6r5c_03bba_odBoxOk 3
      ⟨581, 582, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_od3_19 :
    b6r5c_03bba_odBoxOk 3
      ⟨582, 583, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_od3_20 :
    b6r5c_03bba_odBoxOk 3
      ⟨583, 584, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_od3_21 :
    b6r5c_03bba_odBoxOk 3
      ⟨584, 585, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_od3_22 :
    b6r5c_03bba_odBoxOk 3
      ⟨585, 586, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_od3_23 :
    b6r5c_03bba_odBoxOk 3
      ⟨586, 587, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_od3_24 :
    b6r5c_03bba_odBoxOk 3
      ⟨587, 588, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_od3_25 :
    b6r5c_03bba_odBoxOk 3
      ⟨588, 589, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_od3_26 :
    b6r5c_03bba_odBoxOk 3
      ⟨589, 590, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_od3_27 :
    b6r5c_03bba_odBoxOk 3
      ⟨590, 591, 128, 44, 17, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_od3_28 :
    b6r5c_03bba_odBoxOk 3
      ⟨1182, 1183, 256, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_od3_29 :
    b6r5c_03bba_odBoxOk 3
      ⟨1183, 1184, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_od3_30 :
    b6r5c_03bba_odBoxOk 3
      ⟨1184, 1185, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_od3_31 :
    b6r5c_03bba_odBoxOk 3
      ⟨1185, 1186, 256, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_od3_32 :
    b6r5c_03bba_odBoxOk 3
      ⟨1186, 1187, 256, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_od3_33 :
    b6r5c_03bba_odBoxOk 3
      ⟨1187, 1188, 256, 50, 18, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_od3_34 :
    b6r5c_03bba_odBoxOk 3
      ⟨2376, 2377, 512, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_od3_35 :
    b6r5c_03bba_odBoxOk 3
      ⟨2377, 2378, 512, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_od3_36 :
    b6r5c_03bba_odBoxOk 3
      ⟨2378, 2379, 512, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_od3_37 :
    b6r5c_03bba_odBoxOk 3
      ⟨2379, 2380, 512, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_od3_38 :
    b6r5c_03bba_odBoxOk 3
      ⟨2380, 2381, 512, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_od3_39 :
    b6r5c_03bba_odBoxOk 3
      ⟨2381, 2382, 512, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_od3_40 :
    b6r5c_03bba_odBoxOk 3
      ⟨1191, 1192, 256, 50, 17, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_od3_41 :
    b6r5c_03bba_odBoxOk 3
      ⟨1192, 1193, 256, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_od3_42 :
    b6r5c_03bba_odBoxOk 3
      ⟨1193, 1194, 256, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_od3_43 :
    b6r5c_03bba_odBoxOk 3
      ⟨1194, 1195, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_od3_44 :
    b6r5c_03bba_odBoxOk 3
      ⟨1195, 1196, 256, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_od3_45 :
    b6r5c_03bba_odBoxOk 3
      ⟨598, 599, 128, 44, 17, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_od3_46 :
    b6r5c_03bba_odBoxOk 3
      ⟨599, 600, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_od3_47 :
    b6r5c_03bba_odBoxOk 3
      ⟨600, 601, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_od3_48 :
    b6r5c_03bba_odBoxOk 3
      ⟨601, 602, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_od3_49 :
    b6r5c_03bba_odBoxOk 3
      ⟨602, 603, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_od3_50 :
    b6r5c_03bba_odBoxOk 3
      ⟨603, 604, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_od3_51 :
    b6r5c_03bba_odBoxOk 3
      ⟨302, 303, 64, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_od3_52 :
    b6r5c_03bba_odBoxOk 3
      ⟨303, 304, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_od3_53 :
    b6r5c_03bba_odBoxOk 3
      ⟨304, 305, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_od3_54 :
    b6r5c_03bba_odBoxOk 3
      ⟨305, 306, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_od3_55 :
    b6r5c_03bba_odBoxOk 3
      ⟨306, 307, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_od3_56 :
    b6r5c_03bba_odBoxOk 3
      ⟨307, 308, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_od3_57 :
    b6r5c_03bba_odBoxOk 3
      ⟨308, 309, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_od3_58 :
    b6r5c_03bba_odBoxOk 3
      ⟨309, 310, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_od3_59 :
    b6r5c_03bba_odBoxOk 3
      ⟨155, 156, 32, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_od3_60 :
    b6r5c_03bba_odBoxOk 3
      ⟨156, 157, 32, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_od3_61 :
    b6r5c_03bba_odBoxOk 3
      ⟨157, 158, 32, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_od3_62 :
    b6r5c_03bba_odBoxOk 3
      ⟨158, 159, 32, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_od3_63 :
    b6r5c_03bba_odBoxOk 3
      ⟨159, 160, 32, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_od3_64 :
    b6r5c_03bba_odBoxOk 3
      ⟨160, 161, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_od3_65 :
    b6r5c_03bba_odBoxOk 3
      ⟨161, 162, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_od3_66 :
    b6r5c_03bba_odBoxOk 3
      ⟨162, 163, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_od3_67 :
    b6r5c_03bba_odBoxOk 3
      ⟨163, 164, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_od3_68 :
    b6r5c_03bba_odBoxOk 3
      ⟨82, 83, 16, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_od3_69 :
    b6r5c_03bba_odBoxOk 3
      ⟨83, 84, 16, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_od3_70 :
    b6r5c_03bba_odBoxOk 3
      ⟨84, 85, 16, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_od3_71 :
    b6r5c_03bba_odBoxOk 3
      ⟨85, 86, 16, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_od3_72 :
    b6r5c_03bba_odBoxOk 3
      ⟨86, 87, 16, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_od3_73 :
    b6r5c_03bba_odBoxOk 3
      ⟨87, 88, 16, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_od3_74 :
    b6r5c_03bba_odBoxOk 3
      ⟨88, 89, 16, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_od3_75 :
    b6r5c_03bba_odBoxOk 3
      ⟨89, 90, 16, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_od3_76 :
    b6r5c_03bba_odBoxOk 3
      ⟨90, 91, 16, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_od3_77 :
    b6r5c_03bba_odBoxOk 3
      ⟨91, 92, 16, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_od3_78 :
    b6r5c_03bba_odBoxOk 3
      ⟨92, 93, 16, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_od3_79 :
    b6r5c_03bba_odBoxOk 3
      ⟨93, 94, 16, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_od3_80 :
    b6r5c_03bba_odBoxOk 3
      ⟨94, 95, 16, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_od3_81 :
    b6r5c_03bba_odBoxOk 3
      ⟨95, 96, 16, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_od3_82 :
    b6r5c_03bba_odBoxOk 3
      ⟨96, 97, 16, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_od3_83 :
    b6r5c_03bba_odBoxOk 3
      ⟨97, 98, 16, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_od3_84 :
    b6r5c_03bba_odBoxOk 3
      ⟨98, 99, 16, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_od3_85 :
    b6r5c_03bba_odBoxOk 3
      ⟨99, 100, 16, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_od3_86 :
    b6r5c_03bba_odBoxOk 3
      ⟨100, 101, 16, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_od3_87 :
    b6r5c_03bba_odBoxOk 3
      ⟨101, 102, 16, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_od3_88 :
    b6r5c_03bba_odBoxOk 3
      ⟨102, 103, 16, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_od3_89 :
    b6r5c_03bba_odBoxOk 3
      ⟨103, 104, 16, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_od3_90 :
    b6r5c_03bba_odBoxOk 3
      ⟨104, 105, 16, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_od3_91 :
    b6r5c_03bba_odBoxOk 3
      ⟨105, 106, 16, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_od3_92 :
    b6r5c_03bba_odBoxOk 3
      ⟨106, 107, 16, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_od3_93 :
    b6r5c_03bba_odBoxOk 3
      ⟨107, 108, 16, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_od3_94 :
    b6r5c_03bba_odBoxOk 3
      ⟨108, 109, 16, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_od3_95 :
    b6r5c_03bba_odBoxOk 3
      ⟨109, 110, 16, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_od3_96 :
    b6r5c_03bba_odBoxOk 3
      ⟨110, 111, 16, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_od3_97 :
    b6r5c_03bba_odBoxOk 3
      ⟨111, 112, 16, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_od3_98 :
    b6r5c_03bba_odBoxOk 3
      ⟨112, 113, 16, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_od3_99 :
    b6r5c_03bba_odBoxOk 3
      ⟨113, 114, 16, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_od3_100 :
    b6r5c_03bba_odBoxOk 3
      ⟨114, 115, 16, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_od3_101 :
    b6r5c_03bba_odBoxOk 3
      ⟨115, 116, 16, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_od3_102 :
    b6r5c_03bba_odBoxOk 3
      ⟨116, 117, 16, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_od3_103 :
    b6r5c_03bba_odBoxOk 3
      ⟨117, 118, 16, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_od3_104 :
    b6r5c_03bba_odBoxOk 3
      ⟨118, 119, 16, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_od3_105 :
    b6r5c_03bba_odBoxOk 3
      ⟨119, 120, 16, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_od3_106 :
    b6r5c_03bba_odBoxOk 3
      ⟨120, 121, 16, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_od3_107 :
    b6r5c_03bba_odBoxOk 3
      ⟨121, 122, 16, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_od3_108 :
    b6r5c_03bba_odBoxOk 3
      ⟨122, 123, 16, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_od3_109 :
    b6r5c_03bba_odBoxOk 3
      ⟨123, 124, 16, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_od3_110 :
    b6r5c_03bba_odBoxOk 3
      ⟨124, 125, 16, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_od3_111 :
    b6r5c_03bba_odBoxOk 3
      ⟨125, 126, 16, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_od3_112 :
    b6r5c_03bba_odBoxOk 3
      ⟨126, 127, 16, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_od3_113 :
    b6r5c_03bba_odBoxOk 3
      ⟨127, 128, 16, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_od3_114 :
    b6r5c_03bba_odBoxOk 3
      ⟨128, 129, 16, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_od3_115 :
    b6r5c_03bba_odBoxOk 3
      ⟨129, 130, 16, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_od3_116 :
    b6r5c_03bba_odBoxOk 3
      ⟨130, 131, 16, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_od3_117 :
    b6r5c_03bba_odBoxOk 3
      ⟨262, 263, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_od3_118 :
    b6r5c_03bba_odBoxOk 3
      ⟨263, 264, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_od3_119 :
    b6r5c_03bba_odBoxOk 3
      ⟨264, 265, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_od3_120 :
    b6r5c_03bba_odBoxOk 3
      ⟨265, 266, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_od3_121 :
    b6r5c_03bba_odBoxOk 3
      ⟨266, 267, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_od3_122 :
    b6r5c_03bba_odBoxOk 3
      ⟨267, 268, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_od3_123 :
    b6r5c_03bba_odBoxOk 3
      ⟨268, 269, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_od3_124 :
    b6r5c_03bba_odBoxOk 3
      ⟨269, 270, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_od3_125 :
    b6r5c_03bba_odBoxOk 3
      ⟨270, 271, 32, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_od3_126 :
    b6r5c_03bba_odBoxOk 3
      ⟨271, 272, 32, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_od3_127 :
    b6r5c_03bba_odBoxOk 3
      ⟨272, 273, 32, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_od3_128 :
    b6r5c_03bba_odBoxOk 3
      ⟨546, 547, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_od3_129 :
    b6r5c_03bba_odBoxOk 3
      ⟨547, 548, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_od3_130 :
    b6r5c_03bba_odBoxOk 3
      ⟨548, 549, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_od3_131 :
    b6r5c_03bba_odBoxOk 3
      ⟨549, 550, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_od3_132 :
    b6r5c_03bba_odBoxOk 3
      ⟨550, 551, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_od3_133 :
    b6r5c_03bba_odBoxOk 3
      ⟨551, 552, 64, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_od3_134 :
    b6r5c_03bba_odBoxOk 3
      ⟨552, 553, 64, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_od3_135 :
    b6r5c_03bba_odBoxOk 3
      ⟨553, 554, 64, 40, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_od3_136 :
    b6r5c_03bba_odBoxOk 3
      ⟨1108, 1109, 128, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_od3_137 :
    b6r5c_03bba_odBoxOk 3
      ⟨1109, 1110, 128, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_od3_138 :
    b6r5c_03bba_odBoxOk 3
      ⟨1110, 1111, 128, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_od3_139 :
    b6r5c_03bba_odBoxOk 3
      ⟨1111, 1112, 128, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_od3_140 :
    b6r5c_03bba_odBoxOk 3
      ⟨1112, 1113, 128, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_od3_141 :
    b6r5c_03bba_odBoxOk 3
      ⟨1113, 1114, 128, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_od3_142 :
    b6r5c_03bba_odBoxOk 3
      ⟨1114, 1115, 128, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_od3_143 :
    b6r5c_03bba_odBoxOk 3
      ⟨1115, 1116, 128, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_od3_144 :
    b6r5c_03bba_odBoxOk 3
      ⟨1116, 1117, 128, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_od3_145 :
    b6r5c_03bba_odBoxOk 3
      ⟨1117, 1118, 128, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_od3_146 :
    b6r5c_03bba_odBoxOk 3
      ⟨1118, 1119, 128, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_od3_147 :
    b6r5c_03bba_odBoxOk 3
      ⟨1119, 1120, 128, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_od3_148 :
    b6r5c_03bba_odBoxOk 3
      ⟨1120, 1121, 128, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_od3_149 :
    b6r5c_03bba_odBoxOk 3
      ⟨1121, 1123, 128, 40, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_od3_150 :
    b6r5c_03bba_odBoxOk 3
      ⟨1123, 1125, 128, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_od3_151 :
    b6r5c_03bba_odBoxOk 3
      ⟨1125, 1127, 128, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_od3_152 :
    b6r5c_03bba_odBoxOk 3
      ⟨1127, 1129, 128, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_od3_153 :
    b6r5c_03bba_odBoxOk 3
      ⟨1129, 1131, 128, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_od3_154 :
    b6r5c_03bba_odBoxOk 3
      ⟨1131, 1133, 128, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_od3_155 :
    b6r5c_03bba_odBoxOk 3
      ⟨1133, 1135, 128, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_od3_156 :
    b6r5c_03bba_odBoxOk 3
      ⟨1135, 1139, 128, 40, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_od3_157 :
    b6r5c_03bba_odBoxOk 3
      ⟨1139, 1143, 128, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_od3_158 :
    b6r5c_03bba_odBoxOk 3
      ⟨1143, 1147, 128, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_od3_159 :
    b6r5c_03bba_odBoxOk 3
      ⟨1147, 1151, 128, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_od3_160 :
    b6r5c_03bba_odBoxOk 3
      ⟨1151, 1155, 128, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_od3_161 :
    b6r5c_03bba_odBoxOk 3
      ⟨1155, 1159, 128, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_od3_162 :
    b6r5c_03bba_odBoxOk 3
      ⟨1159, 1163, 128, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_od3_163 :
    b6r5c_03bba_odBoxOk 3
      ⟨1163, 1167, 128, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_od3_164 :
    b6r5c_03bba_odBoxOk 3
      ⟨1167, 1171, 128, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_od3_165 :
    b6r5c_03bba_odBoxOk 3
      ⟨1171, 1175, 128, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_od3_166 :
    b6r5c_03bba_odBoxOk 3
      ⟨1175, 1183, 128, 39, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_od3_167 :
    b6r5c_03bba_odBoxOk 3
      ⟨1183, 1191, 128, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_od3_168 :
    b6r5c_03bba_odBoxOk 3
      ⟨1191, 1199, 128, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_od3_169 :
    b6r5c_03bba_odBoxOk 3
      ⟨1199, 1207, 128, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_od3_170 :
    b6r5c_03bba_odBoxOk 3
      ⟨1207, 1215, 128, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_od3_171 :
    b6r5c_03bba_odBoxOk 3
      ⟨1215, 1223, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_od3_172 :
    b6r5c_03bba_odBoxOk 3
      ⟨1223, 1231, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_od3_173 :
    b6r5c_03bba_odBoxOk 3
      ⟨1231, 1239, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_od3_174 :
    b6r5c_03bba_odBoxOk 3
      ⟨1239, 1247, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_od3_175 :
    b6r5c_03bba_odBoxOk 3
      ⟨1247, 1255, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_od3_176 :
    b6r5c_03bba_odBoxOk 3
      ⟨1255, 1263, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_od3_177 :
    b6r5c_03bba_odBoxOk 3
      ⟨1263, 1271, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_od3_178 :
    b6r5c_03bba_odBoxOk 3
      ⟨1271, 1287, 128, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_od3_179 :
    b6r5c_03bba_odBoxOk 3
      ⟨1287, 1303, 128, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_od3_180 :
    b6r5c_03bba_odBoxOk 3
      ⟨1303, 1319, 128, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_od3_181 :
    b6r5c_03bba_odBoxOk 3
      ⟨1319, 1335, 128, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_od3_182 :
    b6r5c_03bba_odBoxOk 3
      ⟨1335, 1351, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_od3_183 :
    b6r5c_03bba_odBoxOk 3
      ⟨1351, 1367, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_od3_184 :
    b6r5c_03bba_odBoxOk 3
      ⟨1367, 1383, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_od3_185 :
    b6r5c_03bba_odBoxOk 3
      ⟨1383, 1399, 128, 38, 10, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_od3_186 :
    b6r5c_03bba_odBoxOk 3
      ⟨1399, 1415, 128, 38, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_od3_187 :
    b6r5c_03bba_odBoxOk 3
      ⟨1415, 1431, 128, 37, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_od3_188 :
    b6r5c_03bba_odBoxOk 3
      ⟨1431, 1447, 128, 37, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_od3_189 :
    b6r5c_03bba_odBoxOk 3
      ⟨1447, 1463, 128, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_od3_190 :
    b6r5c_03bba_odBoxOk 3
      ⟨1463, 1479, 128, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_od3_191 :
    b6r5c_03bba_odBoxOk 3
      ⟨1479, 1511, 128, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_od3_192 :
    b6r5c_03bba_odBoxOk 3
      ⟨1511, 1543, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_od3_193 :
    b6r5c_03bba_odBoxOk 3
      ⟨1543, 1575, 128, 36, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_od3_194 :
    b6r5c_03bba_odBoxOk 3
      ⟨1575, 1607, 128, 36, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_od3_195 :
    b6r5c_03bba_odBoxOk 3
      ⟨1607, 1639, 128, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_od3_196 :
    b6r5c_03bba_odBoxOk 3
      ⟨1639, 1671, 128, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_od3_197 :
    b6r5c_03bba_odBoxOk 3
      ⟨1671, 1703, 128, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_od3_198 :
    b6r5c_03bba_odBoxOk 3
      ⟨1703, 1735, 128, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_od3_199 :
    b6r5c_03bba_odBoxOk 3
      ⟨1735, 1767, 128, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_od3_200 :
    b6r5c_03bba_odBoxOk 3
      ⟨1767, 1799, 128, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_od3_201 :
    b6r5c_03bba_odBoxOk 3
      ⟨1799, 1831, 128, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_od3_202 :
    b6r5c_03bba_odBoxOk 3
      ⟨1831, 1863, 128, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_od3_203 :
    b6r5c_03bba_odBoxOk 3
      ⟨1863, 1895, 128, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_od3_204 :
    b6r5c_03bba_odBoxOk 3
      ⟨1895, 1927, 128, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_od3_205 :
    b6r5c_03bba_odBoxOk 3
      ⟨1927, 1959, 128, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_od3_206 :
    b6r5c_03bba_odBoxOk 3
      ⟨1959, 2023, 128, 33, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_od3_207 :
    b6r5c_03bba_odBoxOk 3
      ⟨2023, 2087, 128, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_od3_208 :
    b6r5c_03bba_odBoxOk 3
      ⟨2087, 2151, 128, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_od3_209 :
    b6r5c_03bba_odBoxOk 3
      ⟨2151, 2215, 128, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_od3_210 :
    b6r5c_03bba_odBoxOk 3
      ⟨2215, 2279, 128, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_od3_211 :
    b6r5c_03bba_odBoxOk 3
      ⟨2279, 2343, 128, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_od3_212 :
    b6r5c_03bba_odBoxOk 3
      ⟨2343, 2407, 128, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_od3_213 :
    b6r5c_03bba_odBoxOk 3
      ⟨2407, 2471, 128, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_od3_214 :
    b6r5c_03bba_odBoxOk 3
      ⟨2471, 2535, 128, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_od3_215 :
    b6r5c_03bba_odBoxOk 3
      ⟨2535, 2599, 128, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_od3_216 :
    b6r5c_03bba_odBoxOk 3
      ⟨2599, 2663, 128, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_od3_217 :
    b6r5c_03bba_odBoxOk 3
      ⟨2663, 2727, 128, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_od3_218 :
    b6r5c_03bba_odBoxOk 3
      ⟨2727, 2791, 128, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_od3_219 :
    b6r5c_03bba_odBoxOk 3
      ⟨2791, 2855, 128, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_od3_220 :
    b6r5c_03bba_odBoxOk 3
      ⟨2855, 2919, 128, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_od3_221 :
    b6r5c_03bba_odBoxOk 3
      ⟨2919, 2983, 128, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_od3_222 :
    b6r5c_03bba_odBoxOk 3
      ⟨2983, 3111, 128, 25, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_od3_223 :
    b6r5c_03bba_odBoxOk 3
      ⟨3111, 3239, 128, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_od3_224 :
    b6r5c_03bba_odBoxOk 3
      ⟨3239, 3367, 128, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_od3_225 :
    b6r5c_03bba_odBoxOk 3
      ⟨3367, 3495, 128, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_od3_226 :
    b6r5c_03bba_odBoxOk 3
      ⟨3495, 3623, 128, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_od3_227 :
    b6r5c_03bba_odBoxOk 3
      ⟨3623, 3751, 128, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_od3_228 :
    b6r5c_03bba_odBoxOk 3
      ⟨3751, 3879, 128, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_od3_229 :
    b6r5c_03bba_odBoxOk 3
      ⟨3879, 4007, 128, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_od3_230 :
    b6r5c_03bba_odBoxOk 3
      ⟨4007, 4135, 128, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_od3_231 :
    b6r5c_03bba_odBoxOk 3
      ⟨4135, 4263, 128, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_od3_232 :
    b6r5c_03bba_odBoxOk 3
      ⟨4263, 4391, 128, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_od3_233 :
    b6r5c_03bba_odBoxOk 3
      ⟨4391, 4519, 128, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_od3_234 :
    b6r5c_03bba_odBoxOk 3
      ⟨4519, 4647, 128, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_od3_235 :
    b6r5c_03bba_odBoxOk 3
      ⟨4647, 4775, 128, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_od3_236 :
    b6r5c_03bba_odBoxOk 3
      ⟨4775, 4903, 128, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_od3_237 :
    b6r5c_03bba_odBoxOk 3
      ⟨4903, 5031, 128, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_od3_238 :
    b6r5c_03bba_odBoxOk 3
      ⟨5031, 5159, 128, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_od3_239 :
    b6r5c_03bba_odBoxOk 3
      ⟨5159, 5415, 128, 8, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_od3_240 :
    b6r5c_03bba_odBoxOk 3
      ⟨5415, 5671, 128, 6, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_od3_241 :
    b6r5c_03bba_odBoxOk 3
      ⟨11342, 11815, 256, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_od3_242 :
    b6r5c_03bba_odBoxOk 3
      ⟨11815, 12288, 256, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_od3_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r5c_03bba_pPos b6r5c_03bba_pNeg b6r5c_03bba_pPosCol b6r5c_03bba_pNegCol
      41409 41416 111936 111944 80000 3
      48 1
      156 32 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r5c_03bba_pPos b6r5c_03bba_pNeg b6r5c_03bba_pPosCol b6r5c_03bba_pNegCol
      41409 41416 111936 111944 80000 3
      48 1
      4 1 (b6r5c_03bba_od3_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_od3_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_od3_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_od3_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_od3_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_od3_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_od3_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_od3_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_od3_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_od3_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_od3_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_od3_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_od3_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_od3_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_od3_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_od3_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_od3_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_od3_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_od3_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_od3_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_od3_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_od3_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_od3_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_od3_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_od3_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_od3_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_od3_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_od3_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_od3_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_od3_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_od3_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_od3_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_od3_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_od3_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_od3_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_od3_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_od3_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_od3_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_od3_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_od3_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_od3_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_od3_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_od3_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_od3_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_od3_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_od3_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_od3_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_od3_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_od3_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_od3_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_od3_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_od3_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_od3_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_od3_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_od3_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_od3_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_od3_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_od3_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_od3_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_od3_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_od3_59 <|
  hr
private theorem b6r5c_03bba_od3_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r5c_03bba_pPos b6r5c_03bba_pNeg b6r5c_03bba_pPosCol b6r5c_03bba_pNegCol
      41409 41416 111936 111944 80000 3
      48 1
      265 32 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r5c_03bba_pPos b6r5c_03bba_pNeg b6r5c_03bba_pPosCol b6r5c_03bba_pNegCol
      41409 41416 111936 111944 80000 3
      48 1
      156 32 (b6r5c_03bba_od3_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_od3_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_od3_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_od3_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_od3_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_od3_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_od3_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_od3_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_od3_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_od3_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_od3_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_od3_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_od3_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_od3_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_od3_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_od3_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_od3_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_od3_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_od3_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_od3_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_od3_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_od3_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_od3_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_od3_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_od3_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_od3_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_od3_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_od3_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_od3_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_od3_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_od3_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_od3_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_od3_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_od3_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_od3_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_od3_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_od3_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_od3_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_od3_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_od3_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_od3_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_od3_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_od3_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_od3_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_od3_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_od3_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_od3_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_od3_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_od3_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_od3_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_od3_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_od3_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_od3_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_od3_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_od3_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_od3_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_od3_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_od3_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_od3_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_od3_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_od3_119 <|
  hr
private theorem b6r5c_03bba_od3_ok_s2 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r5c_03bba_pPos b6r5c_03bba_pNeg b6r5c_03bba_pPosCol b6r5c_03bba_pNegCol
      41409 41416 111936 111944 80000 3
      48 1
      1303 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r5c_03bba_pPos b6r5c_03bba_pNeg b6r5c_03bba_pPosCol b6r5c_03bba_pNegCol
      41409 41416 111936 111944 80000 3
      48 1
      265 32 (b6r5c_03bba_od3_boxes_c2 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_od3_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_od3_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_od3_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_od3_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_od3_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_od3_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_od3_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_od3_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_od3_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_od3_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_od3_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_od3_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_od3_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_od3_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_od3_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_od3_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_od3_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_od3_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_od3_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_od3_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_od3_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_od3_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_od3_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_od3_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_od3_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_od3_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_od3_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_od3_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_od3_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_od3_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_od3_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_od3_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_od3_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_od3_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_od3_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_od3_155 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_od3_156 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_od3_157 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_od3_158 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_od3_159 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_od3_160 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_od3_161 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_od3_162 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_od3_163 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_od3_164 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_od3_165 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_od3_166 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_od3_167 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_od3_168 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_od3_169 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_od3_170 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_od3_171 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_od3_172 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_od3_173 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_od3_174 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_od3_175 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_od3_176 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_od3_177 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_od3_178 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_od3_179 <|
  hr
private theorem b6r5c_03bba_od3_ok_s3 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r5c_03bba_pPos b6r5c_03bba_pNeg b6r5c_03bba_pPosCol b6r5c_03bba_pNegCol
      41409 41416 111936 111944 80000 3
      48 1
      5415 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r5c_03bba_pPos b6r5c_03bba_pNeg b6r5c_03bba_pPosCol b6r5c_03bba_pNegCol
      41409 41416 111936 111944 80000 3
      48 1
      1303 128 (b6r5c_03bba_od3_boxes_c3 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_od3_180 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_od3_181 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_od3_182 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_od3_183 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_od3_184 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_od3_185 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_od3_186 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_od3_187 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_od3_188 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_od3_189 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_od3_190 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_od3_191 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_od3_192 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_od3_193 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_od3_194 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_od3_195 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_od3_196 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_od3_197 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_od3_198 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_od3_199 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_od3_200 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_od3_201 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_od3_202 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_od3_203 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_od3_204 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_od3_205 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_od3_206 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_od3_207 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_od3_208 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_od3_209 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_od3_210 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_od3_211 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_od3_212 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_od3_213 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_od3_214 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_od3_215 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_od3_216 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_od3_217 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_od3_218 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_od3_219 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_od3_220 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_od3_221 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_od3_222 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_od3_223 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_od3_224 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_od3_225 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_od3_226 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_od3_227 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_od3_228 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_od3_229 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_od3_230 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_od3_231 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_od3_232 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_od3_233 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_od3_234 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_od3_235 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_od3_236 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_od3_237 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_od3_238 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_od3_239 <|
  hr
private theorem b6r5c_03bba_od3_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r5c_03bba_pPos b6r5c_03bba_pNeg b6r5c_03bba_pPosCol b6r5c_03bba_pNegCol
      41409 41416 111936 111944 80000 3
      48 1
      5415 128 b6r5c_03bba_od3_boxes_c4 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_od3_240 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_od3_241 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_od3_242 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem b6r5c_03bba_od3_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r5c_03bba_pPos b6r5c_03bba_pNeg b6r5c_03bba_pPosCol b6r5c_03bba_pNegCol
      41409 41416 111936 111944 80000 3
      48 1
      4 1 b6r5c_03bba_od3_boxes = true :=
  b6r5c_03bba_od3_ok_s0 <|
  b6r5c_03bba_od3_ok_s1 <|
  b6r5c_03bba_od3_ok_s2 <|
  b6r5c_03bba_od3_ok_s3 <|
  b6r5c_03bba_od3_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
