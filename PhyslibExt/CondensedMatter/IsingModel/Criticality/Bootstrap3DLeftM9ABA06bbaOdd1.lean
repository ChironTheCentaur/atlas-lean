/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9ABA06bbaCore

/-!
# Mixed Odd Chunk 1 for `[0.5165,0.51675]x[1.376406,1.377188]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [1..1]` for `m9aba_06bba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9aba_06bba_od1_0 :
    m9aba_06bba_odBoxOk 1
      ⟨32, 33, 16, 46, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od1_1 :
    m9aba_06bba_odBoxOk 1
      ⟨33, 35, 16, 46, 11, 4, true⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od1_2 :
    m9aba_06bba_odBoxOk 1
      ⟨35, 37, 16, 46, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od1_3 :
    m9aba_06bba_odBoxOk 1
      ⟨37, 39, 16, 46, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od1_4 :
    m9aba_06bba_odBoxOk 1
      ⟨39, 41, 16, 46, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od1_5 :
    m9aba_06bba_odBoxOk 1
      ⟨41, 43, 16, 46, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od1_6 :
    m9aba_06bba_odBoxOk 1
      ⟨43, 45, 16, 46, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od1_7 :
    m9aba_06bba_odBoxOk 1
      ⟨45, 47, 16, 46, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od1_8 :
    m9aba_06bba_odBoxOk 1
      ⟨47, 49, 16, 46, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od1_9 :
    m9aba_06bba_odBoxOk 1
      ⟨49, 51, 16, 45, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od1_10 :
    m9aba_06bba_odBoxOk 1
      ⟨51, 53, 16, 45, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od1_11 :
    m9aba_06bba_odBoxOk 1
      ⟨53, 55, 16, 45, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od1_12 :
    m9aba_06bba_odBoxOk 1
      ⟨55, 57, 16, 45, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od1_13 :
    m9aba_06bba_odBoxOk 1
      ⟨57, 59, 16, 45, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od1_14 :
    m9aba_06bba_odBoxOk 1
      ⟨59, 61, 16, 45, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od1_15 :
    m9aba_06bba_odBoxOk 1
      ⟨61, 63, 16, 45, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od1_16 :
    m9aba_06bba_odBoxOk 1
      ⟨63, 65, 16, 45, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od1_17 :
    m9aba_06bba_odBoxOk 1
      ⟨65, 67, 16, 44, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od1_18 :
    m9aba_06bba_odBoxOk 1
      ⟨67, 69, 16, 44, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od1_19 :
    m9aba_06bba_odBoxOk 1
      ⟨69, 71, 16, 44, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od1_20 :
    m9aba_06bba_odBoxOk 1
      ⟨71, 73, 16, 44, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od1_21 :
    m9aba_06bba_odBoxOk 1
      ⟨73, 75, 16, 44, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od1_22 :
    m9aba_06bba_odBoxOk 1
      ⟨75, 77, 16, 44, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od1_23 :
    m9aba_06bba_odBoxOk 1
      ⟨77, 79, 16, 44, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od1_24 :
    m9aba_06bba_odBoxOk 1
      ⟨79, 81, 16, 44, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od1_25 :
    m9aba_06bba_odBoxOk 1
      ⟨81, 83, 16, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od1_26 :
    m9aba_06bba_odBoxOk 1
      ⟨83, 85, 16, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od1_27 :
    m9aba_06bba_odBoxOk 1
      ⟨85, 87, 16, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od1_28 :
    m9aba_06bba_odBoxOk 1
      ⟨87, 89, 16, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od1_29 :
    m9aba_06bba_odBoxOk 1
      ⟨89, 91, 16, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od1_30 :
    m9aba_06bba_odBoxOk 1
      ⟨91, 93, 16, 43, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od1_31 :
    m9aba_06bba_odBoxOk 1
      ⟨93, 95, 16, 43, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od1_32 :
    m9aba_06bba_odBoxOk 1
      ⟨95, 97, 16, 43, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od1_33 :
    m9aba_06bba_odBoxOk 1
      ⟨97, 99, 16, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od1_34 :
    m9aba_06bba_odBoxOk 1
      ⟨99, 101, 16, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od1_35 :
    m9aba_06bba_odBoxOk 1
      ⟨101, 103, 16, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od1_36 :
    m9aba_06bba_odBoxOk 1
      ⟨103, 105, 16, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od1_37 :
    m9aba_06bba_odBoxOk 1
      ⟨105, 107, 16, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od1_38 :
    m9aba_06bba_odBoxOk 1
      ⟨107, 109, 16, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od1_39 :
    m9aba_06bba_odBoxOk 1
      ⟨109, 111, 16, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od1_40 :
    m9aba_06bba_odBoxOk 1
      ⟨111, 113, 16, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od1_41 :
    m9aba_06bba_odBoxOk 1
      ⟨113, 115, 16, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od1_42 :
    m9aba_06bba_odBoxOk 1
      ⟨115, 117, 16, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od1_43 :
    m9aba_06bba_odBoxOk 1
      ⟨117, 119, 16, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od1_44 :
    m9aba_06bba_odBoxOk 1
      ⟨119, 121, 16, 41, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od1_45 :
    m9aba_06bba_odBoxOk 1
      ⟨121, 123, 16, 41, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od1_46 :
    m9aba_06bba_odBoxOk 1
      ⟨123, 125, 16, 41, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od1_47 :
    m9aba_06bba_odBoxOk 1
      ⟨125, 127, 16, 41, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od1_48 :
    m9aba_06bba_odBoxOk 1
      ⟨127, 129, 16, 41, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od1_49 :
    m9aba_06bba_odBoxOk 1
      ⟨129, 131, 16, 40, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od1_50 :
    m9aba_06bba_odBoxOk 1
      ⟨131, 133, 16, 40, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od1_51 :
    m9aba_06bba_odBoxOk 1
      ⟨133, 135, 16, 40, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od1_52 :
    m9aba_06bba_odBoxOk 1
      ⟨135, 137, 16, 40, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od1_53 :
    m9aba_06bba_odBoxOk 1
      ⟨137, 139, 16, 40, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od1_54 :
    m9aba_06bba_odBoxOk 1
      ⟨139, 141, 16, 40, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od1_55 :
    m9aba_06bba_odBoxOk 1
      ⟨141, 143, 16, 40, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od1_56 :
    m9aba_06bba_odBoxOk 1
      ⟨143, 145, 16, 40, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od1_57 :
    m9aba_06bba_odBoxOk 1
      ⟨145, 147, 16, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od1_58 :
    m9aba_06bba_odBoxOk 1
      ⟨147, 149, 16, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od1_59 :
    m9aba_06bba_odBoxOk 1
      ⟨149, 151, 16, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od1_60 :
    m9aba_06bba_odBoxOk 1
      ⟨151, 153, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od1_61 :
    m9aba_06bba_odBoxOk 1
      ⟨153, 155, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od1_62 :
    m9aba_06bba_odBoxOk 1
      ⟨155, 157, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od1_63 :
    m9aba_06bba_odBoxOk 1
      ⟨157, 159, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od1_64 :
    m9aba_06bba_odBoxOk 1
      ⟨159, 161, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od1_65 :
    m9aba_06bba_odBoxOk 1
      ⟨161, 163, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od1_66 :
    m9aba_06bba_odBoxOk 1
      ⟨163, 165, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od1_67 :
    m9aba_06bba_odBoxOk 1
      ⟨165, 167, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od1_68 :
    m9aba_06bba_odBoxOk 1
      ⟨167, 169, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od1_69 :
    m9aba_06bba_odBoxOk 1
      ⟨169, 171, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od1_70 :
    m9aba_06bba_odBoxOk 1
      ⟨171, 173, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od1_71 :
    m9aba_06bba_odBoxOk 1
      ⟨173, 175, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od1_72 :
    m9aba_06bba_odBoxOk 1
      ⟨175, 177, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od1_73 :
    m9aba_06bba_odBoxOk 1
      ⟨177, 179, 16, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od1_74 :
    m9aba_06bba_odBoxOk 1
      ⟨179, 181, 16, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od1_75 :
    m9aba_06bba_odBoxOk 1
      ⟨181, 183, 16, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od1_76 :
    m9aba_06bba_odBoxOk 1
      ⟨183, 185, 16, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od1_77 :
    m9aba_06bba_odBoxOk 1
      ⟨185, 187, 16, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od1_78 :
    m9aba_06bba_odBoxOk 1
      ⟨187, 189, 16, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od1_79 :
    m9aba_06bba_odBoxOk 1
      ⟨189, 191, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od1_80 :
    m9aba_06bba_odBoxOk 1
      ⟨191, 193, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od1_81 :
    m9aba_06bba_odBoxOk 1
      ⟨193, 195, 16, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od1_82 :
    m9aba_06bba_odBoxOk 1
      ⟨195, 197, 16, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od1_83 :
    m9aba_06bba_odBoxOk 1
      ⟨197, 199, 16, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od1_84 :
    m9aba_06bba_odBoxOk 1
      ⟨199, 201, 16, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od1_85 :
    m9aba_06bba_odBoxOk 1
      ⟨201, 203, 16, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od1_86 :
    m9aba_06bba_odBoxOk 1
      ⟨203, 205, 16, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od1_87 :
    m9aba_06bba_odBoxOk 1
      ⟨205, 207, 16, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od1_88 :
    m9aba_06bba_odBoxOk 1
      ⟨207, 209, 16, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od1_89 :
    m9aba_06bba_odBoxOk 1
      ⟨209, 211, 16, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od1_90 :
    m9aba_06bba_odBoxOk 1
      ⟨211, 215, 16, 35, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od1_91 :
    m9aba_06bba_odBoxOk 1
      ⟨215, 219, 16, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od1_92 :
    m9aba_06bba_odBoxOk 1
      ⟨219, 223, 16, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od1_93 :
    m9aba_06bba_odBoxOk 1
      ⟨223, 227, 16, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od1_94 :
    m9aba_06bba_odBoxOk 1
      ⟨227, 231, 16, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od1_95 :
    m9aba_06bba_odBoxOk 1
      ⟨231, 235, 16, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od1_96 :
    m9aba_06bba_odBoxOk 1
      ⟨235, 239, 16, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od1_97 :
    m9aba_06bba_odBoxOk 1
      ⟨239, 243, 16, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od1_98 :
    m9aba_06bba_odBoxOk 1
      ⟨243, 247, 16, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od1_99 :
    m9aba_06bba_odBoxOk 1
      ⟨247, 251, 16, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od1_100 :
    m9aba_06bba_odBoxOk 1
      ⟨251, 255, 16, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od1_101 :
    m9aba_06bba_odBoxOk 1
      ⟨255, 263, 16, 33, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od1_102 :
    m9aba_06bba_odBoxOk 1
      ⟨263, 271, 16, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od1_103 :
    m9aba_06bba_odBoxOk 1
      ⟨271, 279, 16, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od1_104 :
    m9aba_06bba_odBoxOk 1
      ⟨279, 287, 16, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od1_105 :
    m9aba_06bba_odBoxOk 1
      ⟨287, 295, 16, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od1_106 :
    m9aba_06bba_odBoxOk 1
      ⟨295, 303, 16, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od1_107 :
    m9aba_06bba_odBoxOk 1
      ⟨303, 311, 16, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od1_108 :
    m9aba_06bba_odBoxOk 1
      ⟨311, 319, 16, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od1_109 :
    m9aba_06bba_odBoxOk 1
      ⟨319, 327, 16, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od1_110 :
    m9aba_06bba_odBoxOk 1
      ⟨327, 335, 16, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od1_111 :
    m9aba_06bba_odBoxOk 1
      ⟨335, 343, 16, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od1_112 :
    m9aba_06bba_odBoxOk 1
      ⟨343, 351, 16, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od1_113 :
    m9aba_06bba_odBoxOk 1
      ⟨351, 367, 16, 27, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od1_114 :
    m9aba_06bba_odBoxOk 1
      ⟨367, 383, 16, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od1_115 :
    m9aba_06bba_odBoxOk 1
      ⟨383, 399, 16, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od1_116 :
    m9aba_06bba_odBoxOk 1
      ⟨399, 415, 16, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od1_117 :
    m9aba_06bba_odBoxOk 1
      ⟨415, 431, 16, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od1_118 :
    m9aba_06bba_odBoxOk 1
      ⟨431, 447, 16, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od1_119 :
    m9aba_06bba_odBoxOk 1
      ⟨447, 463, 16, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od1_120 :
    m9aba_06bba_odBoxOk 1
      ⟨463, 479, 16, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od1_121 :
    m9aba_06bba_odBoxOk 1
      ⟨479, 495, 16, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od1_122 :
    m9aba_06bba_odBoxOk 1
      ⟨495, 511, 16, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od1_123 :
    m9aba_06bba_odBoxOk 1
      ⟨511, 527, 16, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od1_124 :
    m9aba_06bba_odBoxOk 1
      ⟨527, 543, 16, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od1_125 :
    m9aba_06bba_odBoxOk 1
      ⟨543, 575, 16, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od1_126 :
    m9aba_06bba_odBoxOk 1
      ⟨575, 607, 16, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od1_127 :
    m9aba_06bba_odBoxOk 1
      ⟨607, 639, 16, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od1_128 :
    m9aba_06bba_odBoxOk 1
      ⟨639, 671, 16, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od1_129 :
    m9aba_06bba_odBoxOk 1
      ⟨671, 703, 16, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od1_130 :
    m9aba_06bba_odBoxOk 1
      ⟨703, 735, 16, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od1_131 :
    m9aba_06bba_odBoxOk 1
      ⟨735, 768, 16, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od1_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9aba_06bba_pPos m9aba_06bba_pNeg m9aba_06bba_pPosCol m9aba_06bba_pNegCol
      16528 16536 44045 44070 32000 1
      48 1
      151 16 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9aba_06bba_pPos m9aba_06bba_pNeg m9aba_06bba_pPosCol m9aba_06bba_pNegCol
      16528 16536 44045 44070 32000 1
      48 1
      2 1 (m9aba_06bba_od1_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od1_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od1_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od1_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od1_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od1_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od1_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od1_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od1_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od1_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od1_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od1_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od1_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od1_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od1_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od1_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od1_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od1_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od1_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od1_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od1_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od1_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od1_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od1_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od1_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od1_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od1_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od1_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od1_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od1_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od1_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od1_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od1_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od1_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od1_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od1_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od1_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od1_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od1_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od1_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od1_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od1_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od1_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od1_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od1_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od1_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od1_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od1_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od1_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od1_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od1_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od1_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od1_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od1_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od1_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od1_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od1_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od1_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od1_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od1_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od1_59 <|
  hr
private theorem m9aba_06bba_od1_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9aba_06bba_pPos m9aba_06bba_pNeg m9aba_06bba_pPosCol m9aba_06bba_pNegCol
      16528 16536 44045 44070 32000 1
      48 1
      463 16 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9aba_06bba_pPos m9aba_06bba_pNeg m9aba_06bba_pPosCol m9aba_06bba_pNegCol
      16528 16536 44045 44070 32000 1
      48 1
      151 16 (m9aba_06bba_od1_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od1_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od1_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od1_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od1_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od1_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od1_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od1_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od1_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od1_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od1_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od1_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od1_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od1_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od1_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od1_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od1_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od1_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od1_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od1_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od1_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od1_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od1_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od1_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od1_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od1_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od1_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od1_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od1_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od1_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od1_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od1_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od1_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od1_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od1_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od1_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od1_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od1_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od1_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od1_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od1_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od1_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od1_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od1_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od1_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od1_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od1_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od1_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od1_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od1_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od1_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od1_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od1_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od1_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od1_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od1_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od1_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od1_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od1_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od1_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od1_119 <|
  hr
private theorem m9aba_06bba_od1_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9aba_06bba_pPos m9aba_06bba_pNeg m9aba_06bba_pPosCol m9aba_06bba_pNegCol
      16528 16536 44045 44070 32000 1
      48 1
      463 16 m9aba_06bba_od1_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od1_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od1_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od1_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od1_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od1_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od1_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od1_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od1_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od1_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od1_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od1_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od1_131 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m9aba_06bba_od1_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9aba_06bba_pPos m9aba_06bba_pNeg m9aba_06bba_pPosCol m9aba_06bba_pNegCol
      16528 16536 44045 44070 32000 1
      48 1
      2 1 m9aba_06bba_od1_boxes = true :=
  m9aba_06bba_od1_ok_s0 <|
  m9aba_06bba_od1_ok_s1 <|
  m9aba_06bba_od1_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
