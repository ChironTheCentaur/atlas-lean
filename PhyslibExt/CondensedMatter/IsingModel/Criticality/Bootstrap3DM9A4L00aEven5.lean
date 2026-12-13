/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DM9A4L00aCore

/-!
# Mixed Even Chunk 5 for `[0.516,0.5165]x[1.36625,1.367031]` (`P46-C2b-7`)

Even spins `ℓ ∈ [10..10]` for `m9a4l_00a` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9a4l_00a_ev10_0 :
    m9a4l_00a_evBoxOk 10 ⟨176, 177, 16, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9a4l_00a_ev10_1 :
    m9a4l_00a_evBoxOk 10 ⟨177, 178, 16, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9a4l_00a_ev10_2 :
    m9a4l_00a_evBoxOk 10 ⟨178, 179, 16, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9a4l_00a_ev10_3 :
    m9a4l_00a_evBoxOk 10 ⟨179, 180, 16, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9a4l_00a_ev10_4 :
    m9a4l_00a_evBoxOk 10 ⟨180, 181, 16, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9a4l_00a_ev10_5 :
    m9a4l_00a_evBoxOk 10 ⟨181, 182, 16, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9a4l_00a_ev10_6 :
    m9a4l_00a_evBoxOk 10 ⟨182, 183, 16, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9a4l_00a_ev10_7 :
    m9a4l_00a_evBoxOk 10 ⟨183, 184, 16, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9a4l_00a_ev10_8 :
    m9a4l_00a_evBoxOk 10 ⟨184, 185, 16, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9a4l_00a_ev10_9 :
    m9a4l_00a_evBoxOk 10 ⟨185, 186, 16, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9a4l_00a_ev10_10 :
    m9a4l_00a_evBoxOk 10 ⟨186, 187, 16, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9a4l_00a_ev10_11 :
    m9a4l_00a_evBoxOk 10 ⟨187, 188, 16, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9a4l_00a_ev10_12 :
    m9a4l_00a_evBoxOk 10 ⟨188, 189, 16, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9a4l_00a_ev10_13 :
    m9a4l_00a_evBoxOk 10 ⟨189, 190, 16, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9a4l_00a_ev10_14 :
    m9a4l_00a_evBoxOk 10 ⟨190, 191, 16, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9a4l_00a_ev10_15 :
    m9a4l_00a_evBoxOk 10 ⟨191, 192, 16, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9a4l_00a_ev10_16 :
    m9a4l_00a_evBoxOk 10 ⟨192, 193, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9a4l_00a_ev10_17 :
    m9a4l_00a_evBoxOk 10 ⟨193, 194, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9a4l_00a_ev10_18 :
    m9a4l_00a_evBoxOk 10 ⟨194, 195, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9a4l_00a_ev10_19 :
    m9a4l_00a_evBoxOk 10 ⟨195, 196, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9a4l_00a_ev10_20 :
    m9a4l_00a_evBoxOk 10 ⟨196, 197, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9a4l_00a_ev10_21 :
    m9a4l_00a_evBoxOk 10 ⟨197, 198, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9a4l_00a_ev10_22 :
    m9a4l_00a_evBoxOk 10 ⟨99, 100, 8, 18, 6, 1⟩ = true := by
  decide +kernel
private theorem m9a4l_00a_ev10_23 :
    m9a4l_00a_evBoxOk 10 ⟨100, 101, 8, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m9a4l_00a_ev10_24 :
    m9a4l_00a_evBoxOk 10 ⟨101, 102, 8, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m9a4l_00a_ev10_25 :
    m9a4l_00a_evBoxOk 10 ⟨102, 103, 8, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9a4l_00a_ev10_26 :
    m9a4l_00a_evBoxOk 10 ⟨103, 104, 8, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9a4l_00a_ev10_27 :
    m9a4l_00a_evBoxOk 10 ⟨104, 105, 8, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9a4l_00a_ev10_28 :
    m9a4l_00a_evBoxOk 10 ⟨105, 106, 8, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9a4l_00a_ev10_29 :
    m9a4l_00a_evBoxOk 10 ⟨106, 107, 8, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9a4l_00a_ev10_30 :
    m9a4l_00a_evBoxOk 10 ⟨107, 108, 8, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9a4l_00a_ev10_31 :
    m9a4l_00a_evBoxOk 10 ⟨108, 109, 8, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9a4l_00a_ev10_32 :
    m9a4l_00a_evBoxOk 10 ⟨109, 110, 8, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9a4l_00a_ev10_33 :
    m9a4l_00a_evBoxOk 10 ⟨110, 111, 8, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9a4l_00a_ev10_34 :
    m9a4l_00a_evBoxOk 10 ⟨111, 112, 8, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9a4l_00a_ev10_35 :
    m9a4l_00a_evBoxOk 10 ⟨112, 113, 8, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m9a4l_00a_ev10_36 :
    m9a4l_00a_evBoxOk 10 ⟨113, 114, 8, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m9a4l_00a_ev10_37 :
    m9a4l_00a_evBoxOk 10 ⟨114, 115, 8, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m9a4l_00a_ev10_38 :
    m9a4l_00a_evBoxOk 10 ⟨115, 116, 8, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m9a4l_00a_ev10_39 :
    m9a4l_00a_evBoxOk 10 ⟨116, 117, 8, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m9a4l_00a_ev10_40 :
    m9a4l_00a_evBoxOk 10 ⟨117, 118, 8, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m9a4l_00a_ev10_41 :
    m9a4l_00a_evBoxOk 10 ⟨118, 119, 8, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m9a4l_00a_ev10_42 :
    m9a4l_00a_evBoxOk 10 ⟨119, 120, 8, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m9a4l_00a_ev10_43 :
    m9a4l_00a_evBoxOk 10 ⟨120, 121, 8, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9a4l_00a_ev10_44 :
    m9a4l_00a_evBoxOk 10 ⟨121, 122, 8, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9a4l_00a_ev10_45 :
    m9a4l_00a_evBoxOk 10 ⟨122, 123, 8, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9a4l_00a_ev10_46 :
    m9a4l_00a_evBoxOk 10 ⟨123, 124, 8, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9a4l_00a_ev10_47 :
    m9a4l_00a_evBoxOk 10 ⟨124, 125, 8, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9a4l_00a_ev10_48 :
    m9a4l_00a_evBoxOk 10 ⟨125, 126, 8, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9a4l_00a_ev10_49 :
    m9a4l_00a_evBoxOk 10 ⟨126, 127, 8, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9a4l_00a_ev10_50 :
    m9a4l_00a_evBoxOk 10 ⟨127, 128, 8, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9a4l_00a_ev10_51 :
    m9a4l_00a_evBoxOk 10 ⟨128, 129, 8, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m9a4l_00a_ev10_52 :
    m9a4l_00a_evBoxOk 10 ⟨129, 130, 8, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m9a4l_00a_ev10_53 :
    m9a4l_00a_evBoxOk 10 ⟨130, 131, 8, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m9a4l_00a_ev10_54 :
    m9a4l_00a_evBoxOk 10 ⟨131, 132, 8, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m9a4l_00a_ev10_55 :
    m9a4l_00a_evBoxOk 10 ⟨132, 133, 8, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m9a4l_00a_ev10_56 :
    m9a4l_00a_evBoxOk 10 ⟨133, 135, 8, 16, 5, 1⟩ = true := by
  decide +kernel
private theorem m9a4l_00a_ev10_57 :
    m9a4l_00a_evBoxOk 10 ⟨135, 137, 8, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m9a4l_00a_ev10_58 :
    m9a4l_00a_evBoxOk 10 ⟨137, 139, 8, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m9a4l_00a_ev10_59 :
    m9a4l_00a_evBoxOk 10 ⟨139, 141, 8, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m9a4l_00a_ev10_60 :
    m9a4l_00a_evBoxOk 10 ⟨141, 143, 8, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m9a4l_00a_ev10_61 :
    m9a4l_00a_evBoxOk 10 ⟨143, 145, 8, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m9a4l_00a_ev10_62 :
    m9a4l_00a_evBoxOk 10 ⟨145, 147, 8, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem m9a4l_00a_ev10_63 :
    m9a4l_00a_evBoxOk 10 ⟨147, 149, 8, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem m9a4l_00a_ev10_64 :
    m9a4l_00a_evBoxOk 10 ⟨149, 151, 8, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem m9a4l_00a_ev10_65 :
    m9a4l_00a_evBoxOk 10 ⟨151, 153, 8, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem m9a4l_00a_ev10_66 :
    m9a4l_00a_evBoxOk 10 ⟨153, 155, 8, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem m9a4l_00a_ev10_67 :
    m9a4l_00a_evBoxOk 10 ⟨155, 157, 8, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem m9a4l_00a_ev10_68 :
    m9a4l_00a_evBoxOk 10 ⟨157, 159, 8, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem m9a4l_00a_ev10_69 :
    m9a4l_00a_evBoxOk 10 ⟨159, 161, 8, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem m9a4l_00a_ev10_70 :
    m9a4l_00a_evBoxOk 10 ⟨161, 163, 8, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m9a4l_00a_ev10_71 :
    m9a4l_00a_evBoxOk 10 ⟨163, 165, 8, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m9a4l_00a_ev10_72 :
    m9a4l_00a_evBoxOk 10 ⟨165, 167, 8, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m9a4l_00a_ev10_73 :
    m9a4l_00a_evBoxOk 10 ⟨167, 169, 8, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m9a4l_00a_ev10_74 :
    m9a4l_00a_evBoxOk 10 ⟨169, 171, 8, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m9a4l_00a_ev10_75 :
    m9a4l_00a_evBoxOk 10 ⟨171, 173, 8, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m9a4l_00a_ev10_76 :
    m9a4l_00a_evBoxOk 10 ⟨173, 175, 8, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m9a4l_00a_ev10_77 :
    m9a4l_00a_evBoxOk 10 ⟨175, 177, 8, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m9a4l_00a_ev10_78 :
    m9a4l_00a_evBoxOk 10 ⟨177, 179, 8, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m9a4l_00a_ev10_79 :
    m9a4l_00a_evBoxOk 10 ⟨179, 181, 8, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m9a4l_00a_ev10_80 :
    m9a4l_00a_evBoxOk 10 ⟨181, 183, 8, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m9a4l_00a_ev10_81 :
    m9a4l_00a_evBoxOk 10 ⟨183, 185, 8, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m9a4l_00a_ev10_82 :
    m9a4l_00a_evBoxOk 10 ⟨185, 187, 8, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m9a4l_00a_ev10_83 :
    m9a4l_00a_evBoxOk 10 ⟨187, 189, 8, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m9a4l_00a_ev10_84 :
    m9a4l_00a_evBoxOk 10 ⟨189, 191, 8, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m9a4l_00a_ev10_85 :
    m9a4l_00a_evBoxOk 10 ⟨191, 193, 8, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m9a4l_00a_ev10_86 :
    m9a4l_00a_evBoxOk 10 ⟨193, 195, 8, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem m9a4l_00a_ev10_87 :
    m9a4l_00a_evBoxOk 10 ⟨195, 197, 8, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem m9a4l_00a_ev10_88 :
    m9a4l_00a_evBoxOk 10 ⟨197, 199, 8, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem m9a4l_00a_ev10_89 :
    m9a4l_00a_evBoxOk 10 ⟨199, 201, 8, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem m9a4l_00a_ev10_90 :
    m9a4l_00a_evBoxOk 10 ⟨201, 203, 8, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem m9a4l_00a_ev10_91 :
    m9a4l_00a_evBoxOk 10 ⟨203, 207, 8, 12, 4, 1⟩ = true := by
  decide +kernel
private theorem m9a4l_00a_ev10_92 :
    m9a4l_00a_evBoxOk 10 ⟨207, 211, 8, 12, 4, 1⟩ = true := by
  decide +kernel
private theorem m9a4l_00a_ev10_93 :
    m9a4l_00a_evBoxOk 10 ⟨211, 215, 8, 11, 4, 1⟩ = true := by
  decide +kernel
private theorem m9a4l_00a_ev10_94 :
    m9a4l_00a_evBoxOk 10 ⟨215, 219, 8, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem m9a4l_00a_ev10_95 :
    m9a4l_00a_evBoxOk 10 ⟨219, 223, 8, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem m9a4l_00a_ev10_96 :
    m9a4l_00a_evBoxOk 10 ⟨223, 227, 8, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem m9a4l_00a_ev10_97 :
    m9a4l_00a_evBoxOk 10 ⟨227, 231, 8, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem m9a4l_00a_ev10_98 :
    m9a4l_00a_evBoxOk 10 ⟨231, 235, 8, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem m9a4l_00a_ev10_99 :
    m9a4l_00a_evBoxOk 10 ⟨235, 239, 8, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem m9a4l_00a_ev10_100 :
    m9a4l_00a_evBoxOk 10 ⟨239, 243, 8, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem m9a4l_00a_ev10_101 :
    m9a4l_00a_evBoxOk 10 ⟨243, 247, 8, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem m9a4l_00a_ev10_102 :
    m9a4l_00a_evBoxOk 10 ⟨247, 251, 8, 9, 4, 0⟩ = true := by
  decide +kernel
private theorem m9a4l_00a_ev10_103 :
    m9a4l_00a_evBoxOk 10 ⟨251, 255, 8, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m9a4l_00a_ev10_104 :
    m9a4l_00a_evBoxOk 10 ⟨255, 259, 8, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m9a4l_00a_ev10_105 :
    m9a4l_00a_evBoxOk 10 ⟨259, 263, 8, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m9a4l_00a_ev10_106 :
    m9a4l_00a_evBoxOk 10 ⟨263, 267, 8, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m9a4l_00a_ev10_107 :
    m9a4l_00a_evBoxOk 10 ⟨267, 271, 8, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m9a4l_00a_ev10_108 :
    m9a4l_00a_evBoxOk 10 ⟨271, 275, 8, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m9a4l_00a_ev10_109 :
    m9a4l_00a_evBoxOk 10 ⟨275, 279, 8, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m9a4l_00a_ev10_110 :
    m9a4l_00a_evBoxOk 10 ⟨279, 283, 8, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m9a4l_00a_ev10_111 :
    m9a4l_00a_evBoxOk 10 ⟨283, 287, 8, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m9a4l_00a_ev10_112 :
    m9a4l_00a_evBoxOk 10 ⟨287, 295, 8, 7, 4, 1⟩ = true := by
  decide +kernel
private theorem m9a4l_00a_ev10_113 :
    m9a4l_00a_evBoxOk 10 ⟨295, 303, 8, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem m9a4l_00a_ev10_114 :
    m9a4l_00a_evBoxOk 10 ⟨303, 311, 8, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem m9a4l_00a_ev10_115 :
    m9a4l_00a_evBoxOk 10 ⟨311, 319, 8, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem m9a4l_00a_ev10_116 :
    m9a4l_00a_evBoxOk 10 ⟨319, 327, 8, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem m9a4l_00a_ev10_117 :
    m9a4l_00a_evBoxOk 10 ⟨327, 335, 8, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem m9a4l_00a_ev10_118 :
    m9a4l_00a_evBoxOk 10 ⟨335, 343, 8, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem m9a4l_00a_ev10_119 :
    m9a4l_00a_evBoxOk 10 ⟨343, 351, 8, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem m9a4l_00a_ev10_120 :
    m9a4l_00a_evBoxOk 10 ⟨351, 359, 8, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem m9a4l_00a_ev10_121 :
    m9a4l_00a_evBoxOk 10 ⟨359, 367, 8, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m9a4l_00a_ev10_122 :
    m9a4l_00a_evBoxOk 10 ⟨367, 375, 8, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m9a4l_00a_ev10_123 :
    m9a4l_00a_evBoxOk 10 ⟨375, 384, 8, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m9a4l_00a_ev10_ok_s0 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9a4l_00a_m11 m9a4l_00a_m12 m9a4l_00a_m22
      m9a4l_00a_m11Col m9a4l_00a_m12Col m9a4l_00a_m22Col
      m9a4l_00a_hsI m9a4l_00a_hσI m9a4l_00a_heI
      10 48 1
      141 8 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9a4l_00a_m11 m9a4l_00a_m12 m9a4l_00a_m22
      m9a4l_00a_m11Col m9a4l_00a_m12Col m9a4l_00a_m22Col
      m9a4l_00a_hsI m9a4l_00a_hσI m9a4l_00a_heI
      10 48 1
      11 1 (m9a4l_00a_ev10_boxes_c0 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4l_00a_ev10_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4l_00a_ev10_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4l_00a_ev10_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4l_00a_ev10_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4l_00a_ev10_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4l_00a_ev10_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4l_00a_ev10_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4l_00a_ev10_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4l_00a_ev10_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4l_00a_ev10_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4l_00a_ev10_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4l_00a_ev10_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4l_00a_ev10_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4l_00a_ev10_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4l_00a_ev10_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4l_00a_ev10_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4l_00a_ev10_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4l_00a_ev10_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4l_00a_ev10_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4l_00a_ev10_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4l_00a_ev10_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4l_00a_ev10_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4l_00a_ev10_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4l_00a_ev10_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4l_00a_ev10_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4l_00a_ev10_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4l_00a_ev10_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4l_00a_ev10_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4l_00a_ev10_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4l_00a_ev10_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4l_00a_ev10_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4l_00a_ev10_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4l_00a_ev10_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4l_00a_ev10_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4l_00a_ev10_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4l_00a_ev10_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4l_00a_ev10_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4l_00a_ev10_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4l_00a_ev10_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4l_00a_ev10_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4l_00a_ev10_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4l_00a_ev10_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4l_00a_ev10_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4l_00a_ev10_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4l_00a_ev10_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4l_00a_ev10_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4l_00a_ev10_46 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4l_00a_ev10_47 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4l_00a_ev10_48 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4l_00a_ev10_49 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4l_00a_ev10_50 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4l_00a_ev10_51 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4l_00a_ev10_52 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4l_00a_ev10_53 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4l_00a_ev10_54 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4l_00a_ev10_55 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4l_00a_ev10_56 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4l_00a_ev10_57 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4l_00a_ev10_58 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4l_00a_ev10_59 <|
  hr
private theorem m9a4l_00a_ev10_ok_s1 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9a4l_00a_m11 m9a4l_00a_m12 m9a4l_00a_m22
      m9a4l_00a_m11Col m9a4l_00a_m12Col m9a4l_00a_m22Col
      m9a4l_00a_hsI m9a4l_00a_hσI m9a4l_00a_heI
      10 48 1
      351 8 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9a4l_00a_m11 m9a4l_00a_m12 m9a4l_00a_m22
      m9a4l_00a_m11Col m9a4l_00a_m12Col m9a4l_00a_m22Col
      m9a4l_00a_hsI m9a4l_00a_hσI m9a4l_00a_heI
      10 48 1
      141 8 (m9a4l_00a_ev10_boxes_c1 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4l_00a_ev10_60 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4l_00a_ev10_61 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4l_00a_ev10_62 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4l_00a_ev10_63 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4l_00a_ev10_64 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4l_00a_ev10_65 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4l_00a_ev10_66 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4l_00a_ev10_67 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4l_00a_ev10_68 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4l_00a_ev10_69 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4l_00a_ev10_70 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4l_00a_ev10_71 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4l_00a_ev10_72 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4l_00a_ev10_73 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4l_00a_ev10_74 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4l_00a_ev10_75 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4l_00a_ev10_76 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4l_00a_ev10_77 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4l_00a_ev10_78 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4l_00a_ev10_79 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4l_00a_ev10_80 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4l_00a_ev10_81 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4l_00a_ev10_82 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4l_00a_ev10_83 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4l_00a_ev10_84 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4l_00a_ev10_85 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4l_00a_ev10_86 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4l_00a_ev10_87 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4l_00a_ev10_88 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4l_00a_ev10_89 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4l_00a_ev10_90 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4l_00a_ev10_91 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4l_00a_ev10_92 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4l_00a_ev10_93 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4l_00a_ev10_94 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4l_00a_ev10_95 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4l_00a_ev10_96 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4l_00a_ev10_97 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4l_00a_ev10_98 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4l_00a_ev10_99 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4l_00a_ev10_100 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4l_00a_ev10_101 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4l_00a_ev10_102 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4l_00a_ev10_103 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4l_00a_ev10_104 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4l_00a_ev10_105 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4l_00a_ev10_106 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4l_00a_ev10_107 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4l_00a_ev10_108 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4l_00a_ev10_109 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4l_00a_ev10_110 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4l_00a_ev10_111 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4l_00a_ev10_112 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4l_00a_ev10_113 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4l_00a_ev10_114 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4l_00a_ev10_115 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4l_00a_ev10_116 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4l_00a_ev10_117 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4l_00a_ev10_118 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4l_00a_ev10_119 <|
  hr
private theorem m9a4l_00a_ev10_ok_last :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9a4l_00a_m11 m9a4l_00a_m12 m9a4l_00a_m22
      m9a4l_00a_m11Col m9a4l_00a_m12Col m9a4l_00a_m22Col
      m9a4l_00a_hsI m9a4l_00a_hσI m9a4l_00a_heI
      10 48 1
      351 8 m9a4l_00a_ev10_boxes_c2 = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4l_00a_ev10_120 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4l_00a_ev10_121 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4l_00a_ev10_122 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4l_00a_ev10_123 <|
  checkEvenSpinBoxesFast_nil (by decide)
theorem m9a4l_00a_ev10_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9a4l_00a_m11 m9a4l_00a_m12 m9a4l_00a_m22
      m9a4l_00a_m11Col m9a4l_00a_m12Col m9a4l_00a_m22Col
      m9a4l_00a_hsI m9a4l_00a_hσI m9a4l_00a_heI
      10 48 1
      11 1 m9a4l_00a_ev10_boxes = true :=
  m9a4l_00a_ev10_ok_s0 <|
  m9a4l_00a_ev10_ok_s1 <|
  m9a4l_00a_ev10_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
