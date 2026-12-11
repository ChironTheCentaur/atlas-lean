/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9ABB00aCore

/-!
# Mixed Odd Chunk 4 for `[0.515,0.5155]x[1.37875,1.380313]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [4..4]` for `m9abb_00a` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9abb_00a_od4_0 :
    m9abb_00a_odBoxOk 4
      ⟨80, 81, 16, 43, 12, 4, true⟩ = true := by
  decide +kernel
private theorem m9abb_00a_od4_1 :
    m9abb_00a_odBoxOk 4
      ⟨81, 82, 16, 43, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9abb_00a_od4_2 :
    m9abb_00a_odBoxOk 4
      ⟨82, 83, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9abb_00a_od4_3 :
    m9abb_00a_odBoxOk 4
      ⟨83, 85, 16, 43, 12, 4, true⟩ = true := by
  decide +kernel
private theorem m9abb_00a_od4_4 :
    m9abb_00a_odBoxOk 4
      ⟨85, 87, 16, 43, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9abb_00a_od4_5 :
    m9abb_00a_odBoxOk 4
      ⟨87, 88, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9abb_00a_od4_6 :
    m9abb_00a_odBoxOk 4
      ⟨88, 89, 16, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_00a_od4_7 :
    m9abb_00a_odBoxOk 4
      ⟨89, 90, 16, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_00a_od4_8 :
    m9abb_00a_odBoxOk 4
      ⟨90, 91, 16, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_00a_od4_9 :
    m9abb_00a_odBoxOk 4
      ⟨91, 92, 16, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_00a_od4_10 :
    m9abb_00a_odBoxOk 4
      ⟨92, 93, 16, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_00a_od4_11 :
    m9abb_00a_odBoxOk 4
      ⟨186, 187, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_00a_od4_12 :
    m9abb_00a_odBoxOk 4
      ⟨187, 188, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_00a_od4_13 :
    m9abb_00a_odBoxOk 4
      ⟨188, 189, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_00a_od4_14 :
    m9abb_00a_odBoxOk 4
      ⟨189, 190, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_00a_od4_15 :
    m9abb_00a_odBoxOk 4
      ⟨190, 191, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_00a_od4_16 :
    m9abb_00a_odBoxOk 4
      ⟨191, 192, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_00a_od4_17 :
    m9abb_00a_odBoxOk 4
      ⟨192, 193, 32, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_00a_od4_18 :
    m9abb_00a_odBoxOk 4
      ⟨386, 387, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_00a_od4_19 :
    m9abb_00a_odBoxOk 4
      ⟨387, 388, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_00a_od4_20 :
    m9abb_00a_odBoxOk 4
      ⟨388, 389, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_00a_od4_21 :
    m9abb_00a_odBoxOk 4
      ⟨389, 390, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_00a_od4_22 :
    m9abb_00a_odBoxOk 4
      ⟨390, 391, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_00a_od4_23 :
    m9abb_00a_odBoxOk 4
      ⟨391, 392, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_00a_od4_24 :
    m9abb_00a_odBoxOk 4
      ⟨392, 393, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_00a_od4_25 :
    m9abb_00a_odBoxOk 4
      ⟨393, 394, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_00a_od4_26 :
    m9abb_00a_odBoxOk 4
      ⟨394, 395, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_00a_od4_27 :
    m9abb_00a_odBoxOk 4
      ⟨395, 396, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_00a_od4_28 :
    m9abb_00a_odBoxOk 4
      ⟨198, 199, 32, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_00a_od4_29 :
    m9abb_00a_odBoxOk 4
      ⟨199, 200, 32, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_00a_od4_30 :
    m9abb_00a_odBoxOk 4
      ⟨200, 201, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_00a_od4_31 :
    m9abb_00a_odBoxOk 4
      ⟨201, 202, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_00a_od4_32 :
    m9abb_00a_odBoxOk 4
      ⟨202, 203, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_00a_od4_33 :
    m9abb_00a_odBoxOk 4
      ⟨203, 204, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_00a_od4_34 :
    m9abb_00a_odBoxOk 4
      ⟨102, 103, 16, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_00a_od4_35 :
    m9abb_00a_odBoxOk 4
      ⟨103, 104, 16, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_00a_od4_36 :
    m9abb_00a_odBoxOk 4
      ⟨104, 105, 16, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_00a_od4_37 :
    m9abb_00a_odBoxOk 4
      ⟨105, 106, 16, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_00a_od4_38 :
    m9abb_00a_odBoxOk 4
      ⟨106, 107, 16, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_00a_od4_39 :
    m9abb_00a_odBoxOk 4
      ⟨107, 108, 16, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_00a_od4_40 :
    m9abb_00a_odBoxOk 4
      ⟨108, 109, 16, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_00a_od4_41 :
    m9abb_00a_odBoxOk 4
      ⟨109, 110, 16, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_00a_od4_42 :
    m9abb_00a_odBoxOk 4
      ⟨110, 111, 16, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_00a_od4_43 :
    m9abb_00a_odBoxOk 4
      ⟨111, 113, 16, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_00a_od4_44 :
    m9abb_00a_odBoxOk 4
      ⟨113, 115, 16, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_00a_od4_45 :
    m9abb_00a_odBoxOk 4
      ⟨115, 117, 16, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_00a_od4_46 :
    m9abb_00a_odBoxOk 4
      ⟨117, 119, 16, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_00a_od4_47 :
    m9abb_00a_odBoxOk 4
      ⟨119, 121, 16, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_00a_od4_48 :
    m9abb_00a_odBoxOk 4
      ⟨121, 123, 16, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_00a_od4_49 :
    m9abb_00a_odBoxOk 4
      ⟨123, 125, 16, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_00a_od4_50 :
    m9abb_00a_odBoxOk 4
      ⟨125, 127, 16, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_00a_od4_51 :
    m9abb_00a_odBoxOk 4
      ⟨127, 129, 16, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_00a_od4_52 :
    m9abb_00a_odBoxOk 4
      ⟨129, 131, 16, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_00a_od4_53 :
    m9abb_00a_odBoxOk 4
      ⟨131, 133, 16, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_00a_od4_54 :
    m9abb_00a_odBoxOk 4
      ⟨133, 135, 16, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_00a_od4_55 :
    m9abb_00a_odBoxOk 4
      ⟨135, 137, 16, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_00a_od4_56 :
    m9abb_00a_odBoxOk 4
      ⟨137, 139, 16, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_00a_od4_57 :
    m9abb_00a_odBoxOk 4
      ⟨139, 141, 16, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_00a_od4_58 :
    m9abb_00a_odBoxOk 4
      ⟨141, 143, 16, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_00a_od4_59 :
    m9abb_00a_odBoxOk 4
      ⟨143, 145, 16, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_00a_od4_60 :
    m9abb_00a_odBoxOk 4
      ⟨145, 147, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_00a_od4_61 :
    m9abb_00a_odBoxOk 4
      ⟨147, 149, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_00a_od4_62 :
    m9abb_00a_odBoxOk 4
      ⟨149, 151, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_00a_od4_63 :
    m9abb_00a_odBoxOk 4
      ⟨151, 153, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_00a_od4_64 :
    m9abb_00a_odBoxOk 4
      ⟨153, 155, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_00a_od4_65 :
    m9abb_00a_odBoxOk 4
      ⟨155, 157, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_00a_od4_66 :
    m9abb_00a_odBoxOk 4
      ⟨157, 159, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_00a_od4_67 :
    m9abb_00a_odBoxOk 4
      ⟨159, 161, 16, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_00a_od4_68 :
    m9abb_00a_odBoxOk 4
      ⟨161, 163, 16, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_00a_od4_69 :
    m9abb_00a_odBoxOk 4
      ⟨163, 164, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_00a_od4_70 :
    m9abb_00a_odBoxOk 4
      ⟨164, 165, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_00a_od4_71 :
    m9abb_00a_odBoxOk 4
      ⟨165, 166, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_00a_od4_72 :
    m9abb_00a_odBoxOk 4
      ⟨166, 167, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_00a_od4_73 :
    m9abb_00a_odBoxOk 4
      ⟨167, 168, 16, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_00a_od4_74 :
    m9abb_00a_odBoxOk 4
      ⟨168, 169, 16, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_00a_od4_75 :
    m9abb_00a_odBoxOk 4
      ⟨169, 170, 16, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_00a_od4_76 :
    m9abb_00a_odBoxOk 4
      ⟨170, 171, 16, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_00a_od4_77 :
    m9abb_00a_odBoxOk 4
      ⟨171, 172, 16, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_00a_od4_78 :
    m9abb_00a_odBoxOk 4
      ⟨172, 173, 16, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_00a_od4_79 :
    m9abb_00a_odBoxOk 4
      ⟨173, 174, 16, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_00a_od4_80 :
    m9abb_00a_odBoxOk 4
      ⟨174, 175, 16, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_00a_od4_81 :
    m9abb_00a_odBoxOk 4
      ⟨175, 176, 16, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_00a_od4_82 :
    m9abb_00a_odBoxOk 4
      ⟨176, 177, 16, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_00a_od4_83 :
    m9abb_00a_odBoxOk 4
      ⟨177, 178, 16, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_00a_od4_84 :
    m9abb_00a_odBoxOk 4
      ⟨178, 179, 16, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_00a_od4_85 :
    m9abb_00a_odBoxOk 4
      ⟨179, 180, 16, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_00a_od4_86 :
    m9abb_00a_odBoxOk 4
      ⟨180, 181, 16, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_00a_od4_87 :
    m9abb_00a_odBoxOk 4
      ⟨181, 182, 16, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_00a_od4_88 :
    m9abb_00a_odBoxOk 4
      ⟨182, 183, 16, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_00a_od4_89 :
    m9abb_00a_odBoxOk 4
      ⟨183, 184, 16, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_00a_od4_90 :
    m9abb_00a_odBoxOk 4
      ⟨184, 185, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_00a_od4_91 :
    m9abb_00a_odBoxOk 4
      ⟨185, 186, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_00a_od4_92 :
    m9abb_00a_odBoxOk 4
      ⟨186, 187, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_00a_od4_93 :
    m9abb_00a_odBoxOk 4
      ⟨187, 188, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_00a_od4_94 :
    m9abb_00a_odBoxOk 4
      ⟨94, 95, 8, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_00a_od4_95 :
    m9abb_00a_odBoxOk 4
      ⟨95, 96, 8, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_00a_od4_96 :
    m9abb_00a_odBoxOk 4
      ⟨96, 97, 8, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_00a_od4_97 :
    m9abb_00a_odBoxOk 4
      ⟨97, 98, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_00a_od4_98 :
    m9abb_00a_odBoxOk 4
      ⟨98, 99, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_00a_od4_99 :
    m9abb_00a_odBoxOk 4
      ⟨99, 100, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_00a_od4_100 :
    m9abb_00a_odBoxOk 4
      ⟨100, 101, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_00a_od4_101 :
    m9abb_00a_odBoxOk 4
      ⟨101, 102, 8, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_00a_od4_102 :
    m9abb_00a_odBoxOk 4
      ⟨102, 103, 8, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_00a_od4_103 :
    m9abb_00a_odBoxOk 4
      ⟨103, 104, 8, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_00a_od4_104 :
    m9abb_00a_odBoxOk 4
      ⟨104, 105, 8, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_00a_od4_105 :
    m9abb_00a_odBoxOk 4
      ⟨105, 107, 8, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_00a_od4_106 :
    m9abb_00a_odBoxOk 4
      ⟨107, 109, 8, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_00a_od4_107 :
    m9abb_00a_odBoxOk 4
      ⟨109, 111, 8, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_00a_od4_108 :
    m9abb_00a_odBoxOk 4
      ⟨111, 113, 8, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_00a_od4_109 :
    m9abb_00a_odBoxOk 4
      ⟨113, 115, 8, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_00a_od4_110 :
    m9abb_00a_odBoxOk 4
      ⟨115, 117, 8, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_00a_od4_111 :
    m9abb_00a_odBoxOk 4
      ⟨117, 119, 8, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_00a_od4_112 :
    m9abb_00a_odBoxOk 4
      ⟨119, 121, 8, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_00a_od4_113 :
    m9abb_00a_odBoxOk 4
      ⟨121, 123, 8, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_00a_od4_114 :
    m9abb_00a_odBoxOk 4
      ⟨123, 125, 8, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_00a_od4_115 :
    m9abb_00a_odBoxOk 4
      ⟨125, 127, 8, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_00a_od4_116 :
    m9abb_00a_odBoxOk 4
      ⟨127, 129, 8, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_00a_od4_117 :
    m9abb_00a_odBoxOk 4
      ⟨129, 133, 8, 32, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_00a_od4_118 :
    m9abb_00a_odBoxOk 4
      ⟨133, 137, 8, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_00a_od4_119 :
    m9abb_00a_odBoxOk 4
      ⟨137, 141, 8, 31, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_00a_od4_120 :
    m9abb_00a_odBoxOk 4
      ⟨141, 145, 8, 31, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_00a_od4_121 :
    m9abb_00a_odBoxOk 4
      ⟨145, 149, 8, 30, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_00a_od4_122 :
    m9abb_00a_odBoxOk 4
      ⟨149, 153, 8, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_00a_od4_123 :
    m9abb_00a_odBoxOk 4
      ⟨153, 157, 8, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_00a_od4_124 :
    m9abb_00a_odBoxOk 4
      ⟨157, 161, 8, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_00a_od4_125 :
    m9abb_00a_odBoxOk 4
      ⟨161, 165, 8, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_00a_od4_126 :
    m9abb_00a_odBoxOk 4
      ⟨165, 169, 8, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_00a_od4_127 :
    m9abb_00a_odBoxOk 4
      ⟨169, 173, 8, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_00a_od4_128 :
    m9abb_00a_odBoxOk 4
      ⟨173, 177, 8, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_00a_od4_129 :
    m9abb_00a_odBoxOk 4
      ⟨177, 181, 8, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_00a_od4_130 :
    m9abb_00a_odBoxOk 4
      ⟨181, 189, 8, 26, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_00a_od4_131 :
    m9abb_00a_odBoxOk 4
      ⟨189, 197, 8, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_00a_od4_132 :
    m9abb_00a_odBoxOk 4
      ⟨197, 205, 8, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_00a_od4_133 :
    m9abb_00a_odBoxOk 4
      ⟨205, 213, 8, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_00a_od4_134 :
    m9abb_00a_odBoxOk 4
      ⟨213, 221, 8, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_00a_od4_135 :
    m9abb_00a_odBoxOk 4
      ⟨221, 229, 8, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_00a_od4_136 :
    m9abb_00a_odBoxOk 4
      ⟨229, 237, 8, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_00a_od4_137 :
    m9abb_00a_odBoxOk 4
      ⟨237, 245, 8, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_00a_od4_138 :
    m9abb_00a_odBoxOk 4
      ⟨245, 253, 8, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_00a_od4_139 :
    m9abb_00a_odBoxOk 4
      ⟨253, 261, 8, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_00a_od4_140 :
    m9abb_00a_odBoxOk 4
      ⟨261, 269, 8, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_00a_od4_141 :
    m9abb_00a_odBoxOk 4
      ⟨269, 277, 8, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_00a_od4_142 :
    m9abb_00a_odBoxOk 4
      ⟨277, 285, 8, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_00a_od4_143 :
    m9abb_00a_odBoxOk 4
      ⟨285, 301, 8, 13, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_00a_od4_144 :
    m9abb_00a_odBoxOk 4
      ⟨301, 317, 8, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_00a_od4_145 :
    m9abb_00a_odBoxOk 4
      ⟨317, 333, 8, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_00a_od4_146 :
    m9abb_00a_odBoxOk 4
      ⟨333, 349, 8, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_00a_od4_147 :
    m9abb_00a_odBoxOk 4
      ⟨349, 365, 8, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_00a_od4_148 :
    m9abb_00a_odBoxOk 4
      ⟨365, 384, 8, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_00a_od4_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9abb_00a_pPos m9abb_00a_pNeg m9abb_00a_pPosCol m9abb_00a_pNegCol
      8240 8248 22060 22085 16000 4
      48 1
      145 16 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9abb_00a_pPos m9abb_00a_pNeg m9abb_00a_pPosCol m9abb_00a_pNegCol
      8240 8248 22060 22085 16000 4
      48 1
      5 1 (m9abb_00a_od4_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00a_od4_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00a_od4_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00a_od4_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00a_od4_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00a_od4_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00a_od4_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00a_od4_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00a_od4_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00a_od4_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00a_od4_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00a_od4_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00a_od4_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00a_od4_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00a_od4_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00a_od4_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00a_od4_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00a_od4_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00a_od4_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00a_od4_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00a_od4_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00a_od4_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00a_od4_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00a_od4_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00a_od4_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00a_od4_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00a_od4_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00a_od4_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00a_od4_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00a_od4_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00a_od4_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00a_od4_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00a_od4_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00a_od4_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00a_od4_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00a_od4_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00a_od4_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00a_od4_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00a_od4_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00a_od4_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00a_od4_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00a_od4_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00a_od4_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00a_od4_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00a_od4_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00a_od4_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00a_od4_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00a_od4_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00a_od4_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00a_od4_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00a_od4_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00a_od4_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00a_od4_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00a_od4_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00a_od4_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00a_od4_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00a_od4_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00a_od4_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00a_od4_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00a_od4_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00a_od4_59 <|
  hr
private theorem m9abb_00a_od4_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9abb_00a_pPos m9abb_00a_pNeg m9abb_00a_pPosCol m9abb_00a_pNegCol
      8240 8248 22060 22085 16000 4
      48 1
      141 8 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9abb_00a_pPos m9abb_00a_pNeg m9abb_00a_pPosCol m9abb_00a_pNegCol
      8240 8248 22060 22085 16000 4
      48 1
      145 16 (m9abb_00a_od4_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00a_od4_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00a_od4_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00a_od4_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00a_od4_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00a_od4_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00a_od4_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00a_od4_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00a_od4_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00a_od4_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00a_od4_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00a_od4_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00a_od4_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00a_od4_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00a_od4_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00a_od4_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00a_od4_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00a_od4_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00a_od4_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00a_od4_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00a_od4_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00a_od4_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00a_od4_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00a_od4_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00a_od4_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00a_od4_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00a_od4_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00a_od4_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00a_od4_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00a_od4_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00a_od4_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00a_od4_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00a_od4_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00a_od4_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00a_od4_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00a_od4_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00a_od4_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00a_od4_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00a_od4_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00a_od4_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00a_od4_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00a_od4_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00a_od4_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00a_od4_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00a_od4_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00a_od4_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00a_od4_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00a_od4_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00a_od4_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00a_od4_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00a_od4_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00a_od4_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00a_od4_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00a_od4_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00a_od4_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00a_od4_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00a_od4_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00a_od4_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00a_od4_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00a_od4_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00a_od4_119 <|
  hr
private theorem m9abb_00a_od4_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9abb_00a_pPos m9abb_00a_pNeg m9abb_00a_pPosCol m9abb_00a_pNegCol
      8240 8248 22060 22085 16000 4
      48 1
      141 8 m9abb_00a_od4_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00a_od4_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00a_od4_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00a_od4_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00a_od4_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00a_od4_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00a_od4_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00a_od4_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00a_od4_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00a_od4_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00a_od4_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00a_od4_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00a_od4_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00a_od4_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00a_od4_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00a_od4_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00a_od4_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00a_od4_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00a_od4_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00a_od4_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00a_od4_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00a_od4_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00a_od4_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00a_od4_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00a_od4_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00a_od4_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00a_od4_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00a_od4_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00a_od4_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00a_od4_148 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m9abb_00a_od4_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9abb_00a_pPos m9abb_00a_pNeg m9abb_00a_pPosCol m9abb_00a_pNegCol
      8240 8248 22060 22085 16000 4
      48 1
      5 1 m9abb_00a_od4_boxes = true :=
  m9abb_00a_od4_ok_s0 <|
  m9abb_00a_od4_ok_s1 <|
  m9abb_00a_od4_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
