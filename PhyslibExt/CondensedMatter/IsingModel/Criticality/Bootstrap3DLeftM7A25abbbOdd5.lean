/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7A25abbbCore

/-!
# Mixed Odd Chunk 5 for `[0.514625,0.515]x[1.23625,1.2375]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [5..5]` for `m7a_25abbb` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m7a_25abbb_od5_0 :
    m7a_25abbb_odBoxOk 5
      ⟨48, 49, 8, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_25abbb_od5_1 :
    m7a_25abbb_odBoxOk 5
      ⟨98, 99, 16, 42, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_25abbb_od5_2 :
    m7a_25abbb_odBoxOk 5
      ⟨99, 100, 16, 42, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_25abbb_od5_3 :
    m7a_25abbb_odBoxOk 5
      ⟨100, 101, 16, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_25abbb_od5_4 :
    m7a_25abbb_odBoxOk 5
      ⟨101, 102, 16, 42, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_25abbb_od5_5 :
    m7a_25abbb_odBoxOk 5
      ⟨204, 205, 32, 42, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_25abbb_od5_6 :
    m7a_25abbb_odBoxOk 5
      ⟨205, 206, 32, 42, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_25abbb_od5_7 :
    m7a_25abbb_odBoxOk 5
      ⟨206, 207, 32, 42, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_25abbb_od5_8 :
    m7a_25abbb_odBoxOk 5
      ⟨207, 208, 32, 42, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_25abbb_od5_9 :
    m7a_25abbb_odBoxOk 5
      ⟨208, 209, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_25abbb_od5_10 :
    m7a_25abbb_odBoxOk 5
      ⟨209, 210, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_25abbb_od5_11 :
    m7a_25abbb_odBoxOk 5
      ⟨210, 211, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_25abbb_od5_12 :
    m7a_25abbb_odBoxOk 5
      ⟨211, 212, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_25abbb_od5_13 :
    m7a_25abbb_odBoxOk 5
      ⟨212, 213, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_25abbb_od5_14 :
    m7a_25abbb_odBoxOk 5
      ⟨213, 214, 32, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_25abbb_od5_15 :
    m7a_25abbb_odBoxOk 5
      ⟨107, 108, 16, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_25abbb_od5_16 :
    m7a_25abbb_odBoxOk 5
      ⟨108, 109, 16, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_25abbb_od5_17 :
    m7a_25abbb_odBoxOk 5
      ⟨109, 110, 16, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_25abbb_od5_18 :
    m7a_25abbb_odBoxOk 5
      ⟨110, 111, 16, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_25abbb_od5_19 :
    m7a_25abbb_odBoxOk 5
      ⟨111, 112, 16, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_25abbb_od5_20 :
    m7a_25abbb_odBoxOk 5
      ⟨112, 113, 16, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_25abbb_od5_21 :
    m7a_25abbb_odBoxOk 5
      ⟨113, 114, 16, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_25abbb_od5_22 :
    m7a_25abbb_odBoxOk 5
      ⟨114, 115, 16, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_25abbb_od5_23 :
    m7a_25abbb_odBoxOk 5
      ⟨115, 116, 16, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_25abbb_od5_24 :
    m7a_25abbb_odBoxOk 5
      ⟨116, 117, 16, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_25abbb_od5_25 :
    m7a_25abbb_odBoxOk 5
      ⟨117, 118, 16, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_25abbb_od5_26 :
    m7a_25abbb_odBoxOk 5
      ⟨118, 119, 16, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_25abbb_od5_27 :
    m7a_25abbb_odBoxOk 5
      ⟨119, 120, 16, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_25abbb_od5_28 :
    m7a_25abbb_odBoxOk 5
      ⟨120, 121, 16, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_25abbb_od5_29 :
    m7a_25abbb_odBoxOk 5
      ⟨121, 122, 16, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_25abbb_od5_30 :
    m7a_25abbb_odBoxOk 5
      ⟨122, 123, 16, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_25abbb_od5_31 :
    m7a_25abbb_odBoxOk 5
      ⟨123, 124, 16, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_25abbb_od5_32 :
    m7a_25abbb_odBoxOk 5
      ⟨124, 125, 16, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_25abbb_od5_33 :
    m7a_25abbb_odBoxOk 5
      ⟨125, 126, 16, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_25abbb_od5_34 :
    m7a_25abbb_odBoxOk 5
      ⟨126, 127, 16, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_25abbb_od5_35 :
    m7a_25abbb_odBoxOk 5
      ⟨127, 128, 16, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_25abbb_od5_36 :
    m7a_25abbb_odBoxOk 5
      ⟨128, 129, 16, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_25abbb_od5_37 :
    m7a_25abbb_odBoxOk 5
      ⟨129, 130, 16, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_25abbb_od5_38 :
    m7a_25abbb_odBoxOk 5
      ⟨130, 131, 16, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_25abbb_od5_39 :
    m7a_25abbb_odBoxOk 5
      ⟨131, 132, 16, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_25abbb_od5_40 :
    m7a_25abbb_odBoxOk 5
      ⟨132, 133, 16, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_25abbb_od5_41 :
    m7a_25abbb_odBoxOk 5
      ⟨133, 134, 16, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_25abbb_od5_42 :
    m7a_25abbb_odBoxOk 5
      ⟨134, 135, 16, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_25abbb_od5_43 :
    m7a_25abbb_odBoxOk 5
      ⟨135, 136, 16, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_25abbb_od5_44 :
    m7a_25abbb_odBoxOk 5
      ⟨136, 137, 16, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_25abbb_od5_45 :
    m7a_25abbb_odBoxOk 5
      ⟨137, 138, 16, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_25abbb_od5_46 :
    m7a_25abbb_odBoxOk 5
      ⟨138, 139, 16, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_25abbb_od5_47 :
    m7a_25abbb_odBoxOk 5
      ⟨139, 140, 16, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_25abbb_od5_48 :
    m7a_25abbb_odBoxOk 5
      ⟨140, 141, 16, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_25abbb_od5_49 :
    m7a_25abbb_odBoxOk 5
      ⟨141, 142, 16, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_25abbb_od5_50 :
    m7a_25abbb_odBoxOk 5
      ⟨142, 143, 16, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_25abbb_od5_51 :
    m7a_25abbb_odBoxOk 5
      ⟨143, 144, 16, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_25abbb_od5_52 :
    m7a_25abbb_odBoxOk 5
      ⟨144, 145, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_25abbb_od5_53 :
    m7a_25abbb_odBoxOk 5
      ⟨145, 146, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_25abbb_od5_54 :
    m7a_25abbb_odBoxOk 5
      ⟨146, 147, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_25abbb_od5_55 :
    m7a_25abbb_odBoxOk 5
      ⟨147, 148, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_25abbb_od5_56 :
    m7a_25abbb_odBoxOk 5
      ⟨74, 75, 8, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_25abbb_od5_57 :
    m7a_25abbb_odBoxOk 5
      ⟨75, 76, 8, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_25abbb_od5_58 :
    m7a_25abbb_odBoxOk 5
      ⟨76, 77, 8, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_25abbb_od5_59 :
    m7a_25abbb_odBoxOk 5
      ⟨77, 78, 8, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_25abbb_od5_60 :
    m7a_25abbb_odBoxOk 5
      ⟨78, 79, 8, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_25abbb_od5_61 :
    m7a_25abbb_odBoxOk 5
      ⟨79, 80, 8, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_25abbb_od5_62 :
    m7a_25abbb_odBoxOk 5
      ⟨80, 81, 8, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_25abbb_od5_63 :
    m7a_25abbb_odBoxOk 5
      ⟨81, 82, 8, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_25abbb_od5_64 :
    m7a_25abbb_odBoxOk 5
      ⟨82, 83, 8, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_25abbb_od5_65 :
    m7a_25abbb_odBoxOk 5
      ⟨83, 84, 8, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_25abbb_od5_66 :
    m7a_25abbb_odBoxOk 5
      ⟨84, 85, 8, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_25abbb_od5_67 :
    m7a_25abbb_odBoxOk 5
      ⟨85, 86, 8, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_25abbb_od5_68 :
    m7a_25abbb_odBoxOk 5
      ⟨43, 44, 4, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_25abbb_od5_69 :
    m7a_25abbb_odBoxOk 5
      ⟨44, 45, 4, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_25abbb_od5_70 :
    m7a_25abbb_odBoxOk 5
      ⟨45, 46, 4, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_25abbb_od5_71 :
    m7a_25abbb_odBoxOk 5
      ⟨46, 47, 4, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_25abbb_od5_72 :
    m7a_25abbb_odBoxOk 5
      ⟨47, 48, 4, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_25abbb_od5_73 :
    m7a_25abbb_odBoxOk 5
      ⟨48, 49, 4, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_25abbb_od5_74 :
    m7a_25abbb_odBoxOk 5
      ⟨49, 50, 4, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_25abbb_od5_75 :
    m7a_25abbb_odBoxOk 5
      ⟨50, 51, 4, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_25abbb_od5_76 :
    m7a_25abbb_odBoxOk 5
      ⟨51, 52, 4, 36, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_25abbb_od5_77 :
    m7a_25abbb_odBoxOk 5
      ⟨52, 53, 4, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_25abbb_od5_78 :
    m7a_25abbb_odBoxOk 5
      ⟨53, 54, 4, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_25abbb_od5_79 :
    m7a_25abbb_odBoxOk 5
      ⟨54, 55, 4, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_25abbb_od5_80 :
    m7a_25abbb_odBoxOk 5
      ⟨55, 57, 4, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_25abbb_od5_81 :
    m7a_25abbb_odBoxOk 5
      ⟨57, 59, 4, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_25abbb_od5_82 :
    m7a_25abbb_odBoxOk 5
      ⟨59, 61, 4, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_25abbb_od5_83 :
    m7a_25abbb_odBoxOk 5
      ⟨61, 63, 4, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_25abbb_od5_84 :
    m7a_25abbb_odBoxOk 5
      ⟨63, 65, 4, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_25abbb_od5_85 :
    m7a_25abbb_odBoxOk 5
      ⟨65, 67, 4, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_25abbb_od5_86 :
    m7a_25abbb_odBoxOk 5
      ⟨67, 69, 4, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_25abbb_od5_87 :
    m7a_25abbb_odBoxOk 5
      ⟨69, 71, 4, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_25abbb_od5_88 :
    m7a_25abbb_odBoxOk 5
      ⟨71, 73, 4, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_25abbb_od5_89 :
    m7a_25abbb_odBoxOk 5
      ⟨73, 75, 4, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_25abbb_od5_90 :
    m7a_25abbb_odBoxOk 5
      ⟨75, 77, 4, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_25abbb_od5_91 :
    m7a_25abbb_odBoxOk 5
      ⟨77, 79, 4, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_25abbb_od5_92 :
    m7a_25abbb_odBoxOk 5
      ⟨79, 83, 4, 29, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_25abbb_od5_93 :
    m7a_25abbb_odBoxOk 5
      ⟨83, 87, 4, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_25abbb_od5_94 :
    m7a_25abbb_odBoxOk 5
      ⟨87, 91, 4, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_25abbb_od5_95 :
    m7a_25abbb_odBoxOk 5
      ⟨91, 95, 4, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_25abbb_od5_96 :
    m7a_25abbb_odBoxOk 5
      ⟨95, 99, 4, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_25abbb_od5_97 :
    m7a_25abbb_odBoxOk 5
      ⟨99, 103, 4, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_25abbb_od5_98 :
    m7a_25abbb_odBoxOk 5
      ⟨103, 107, 4, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_25abbb_od5_99 :
    m7a_25abbb_odBoxOk 5
      ⟨107, 111, 4, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_25abbb_od5_100 :
    m7a_25abbb_odBoxOk 5
      ⟨111, 115, 4, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_25abbb_od5_101 :
    m7a_25abbb_odBoxOk 5
      ⟨115, 119, 4, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_25abbb_od5_102 :
    m7a_25abbb_odBoxOk 5
      ⟨119, 123, 4, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_25abbb_od5_103 :
    m7a_25abbb_odBoxOk 5
      ⟨123, 127, 4, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_25abbb_od5_104 :
    m7a_25abbb_odBoxOk 5
      ⟨127, 131, 4, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_25abbb_od5_105 :
    m7a_25abbb_odBoxOk 5
      ⟨131, 139, 4, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_25abbb_od5_106 :
    m7a_25abbb_odBoxOk 5
      ⟨139, 147, 4, 14, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_25abbb_od5_107 :
    m7a_25abbb_odBoxOk 5
      ⟨147, 155, 4, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_25abbb_od5_108 :
    m7a_25abbb_odBoxOk 5
      ⟨155, 163, 4, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_25abbb_od5_109 :
    m7a_25abbb_odBoxOk 5
      ⟨163, 171, 4, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_25abbb_od5_110 :
    m7a_25abbb_odBoxOk 5
      ⟨171, 179, 4, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_25abbb_od5_111 :
    m7a_25abbb_odBoxOk 5
      ⟨358, 371, 8, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_25abbb_od5_112 :
    m7a_25abbb_odBoxOk 5
      ⟨371, 384, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_25abbb_od5_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7a_25abbb_pPos m7a_25abbb_pNeg m7a_25abbb_pPosCol m7a_25abbb_pNegCol
      4117 4120 9890 9900 8000 5
      48 1
      78 8 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7a_25abbb_pPos m7a_25abbb_pNeg m7a_25abbb_pPosCol m7a_25abbb_pNegCol
      4117 4120 9890 9900 8000 5
      48 1
      6 1 (m7a_25abbb_od5_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_25abbb_od5_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_25abbb_od5_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_25abbb_od5_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_25abbb_od5_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_25abbb_od5_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_25abbb_od5_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_25abbb_od5_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_25abbb_od5_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_25abbb_od5_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_25abbb_od5_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_25abbb_od5_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_25abbb_od5_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_25abbb_od5_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_25abbb_od5_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_25abbb_od5_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_25abbb_od5_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_25abbb_od5_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_25abbb_od5_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_25abbb_od5_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_25abbb_od5_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_25abbb_od5_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_25abbb_od5_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_25abbb_od5_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_25abbb_od5_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_25abbb_od5_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_25abbb_od5_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_25abbb_od5_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_25abbb_od5_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_25abbb_od5_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_25abbb_od5_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_25abbb_od5_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_25abbb_od5_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_25abbb_od5_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_25abbb_od5_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_25abbb_od5_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_25abbb_od5_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_25abbb_od5_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_25abbb_od5_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_25abbb_od5_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_25abbb_od5_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_25abbb_od5_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_25abbb_od5_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_25abbb_od5_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_25abbb_od5_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_25abbb_od5_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_25abbb_od5_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_25abbb_od5_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_25abbb_od5_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_25abbb_od5_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_25abbb_od5_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_25abbb_od5_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_25abbb_od5_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_25abbb_od5_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_25abbb_od5_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_25abbb_od5_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_25abbb_od5_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_25abbb_od5_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_25abbb_od5_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_25abbb_od5_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_25abbb_od5_59 <|
  hr
private theorem m7a_25abbb_od5_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7a_25abbb_pPos m7a_25abbb_pNeg m7a_25abbb_pPosCol m7a_25abbb_pNegCol
      4117 4120 9890 9900 8000 5
      48 1
      78 8 m7a_25abbb_od5_boxes_c1 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_25abbb_od5_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_25abbb_od5_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_25abbb_od5_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_25abbb_od5_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_25abbb_od5_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_25abbb_od5_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_25abbb_od5_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_25abbb_od5_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_25abbb_od5_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_25abbb_od5_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_25abbb_od5_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_25abbb_od5_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_25abbb_od5_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_25abbb_od5_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_25abbb_od5_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_25abbb_od5_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_25abbb_od5_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_25abbb_od5_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_25abbb_od5_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_25abbb_od5_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_25abbb_od5_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_25abbb_od5_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_25abbb_od5_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_25abbb_od5_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_25abbb_od5_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_25abbb_od5_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_25abbb_od5_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_25abbb_od5_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_25abbb_od5_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_25abbb_od5_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_25abbb_od5_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_25abbb_od5_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_25abbb_od5_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_25abbb_od5_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_25abbb_od5_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_25abbb_od5_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_25abbb_od5_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_25abbb_od5_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_25abbb_od5_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_25abbb_od5_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_25abbb_od5_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_25abbb_od5_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_25abbb_od5_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_25abbb_od5_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_25abbb_od5_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_25abbb_od5_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_25abbb_od5_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_25abbb_od5_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_25abbb_od5_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_25abbb_od5_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_25abbb_od5_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_25abbb_od5_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_25abbb_od5_112 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m7a_25abbb_od5_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7a_25abbb_pPos m7a_25abbb_pNeg m7a_25abbb_pPosCol m7a_25abbb_pNegCol
      4117 4120 9890 9900 8000 5
      48 1
      6 1 m7a_25abbb_od5_boxes = true :=
  m7a_25abbb_od5_ok_s0 <|
  m7a_25abbb_od5_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
