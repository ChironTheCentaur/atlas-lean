/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T0904bbabbCore

/-!
# Mixed Odd Chunk 8 for `[0.516875,0.517]x[1.400125,1.40025]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [8..8]` for `m9t09_04bbabb` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9t09_04bbabb_od8_0 :
    m9t09_04bbabb_odBoxOk 8
      ⟨144, 145, 16, 39, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od8_1 :
    m9t09_04bbabb_odBoxOk 8
      ⟨145, 146, 16, 39, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od8_2 :
    m9t09_04bbabb_odBoxOk 8
      ⟨146, 147, 16, 39, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od8_3 :
    m9t09_04bbabb_odBoxOk 8
      ⟨147, 148, 16, 39, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od8_4 :
    m9t09_04bbabb_odBoxOk 8
      ⟨148, 149, 16, 39, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od8_5 :
    m9t09_04bbabb_odBoxOk 8
      ⟨149, 150, 16, 39, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od8_6 :
    m9t09_04bbabb_odBoxOk 8
      ⟨150, 151, 16, 39, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od8_7 :
    m9t09_04bbabb_odBoxOk 8
      ⟨151, 152, 16, 39, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od8_8 :
    m9t09_04bbabb_odBoxOk 8
      ⟨152, 153, 16, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od8_9 :
    m9t09_04bbabb_odBoxOk 8
      ⟨153, 154, 16, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od8_10 :
    m9t09_04bbabb_odBoxOk 8
      ⟨308, 309, 32, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od8_11 :
    m9t09_04bbabb_odBoxOk 8
      ⟨309, 310, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od8_12 :
    m9t09_04bbabb_odBoxOk 8
      ⟨310, 311, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od8_13 :
    m9t09_04bbabb_odBoxOk 8
      ⟨311, 312, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od8_14 :
    m9t09_04bbabb_odBoxOk 8
      ⟨312, 313, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od8_15 :
    m9t09_04bbabb_odBoxOk 8
      ⟨313, 314, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od8_16 :
    m9t09_04bbabb_odBoxOk 8
      ⟨314, 315, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od8_17 :
    m9t09_04bbabb_odBoxOk 8
      ⟨315, 316, 32, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od8_18 :
    m9t09_04bbabb_odBoxOk 8
      ⟨316, 317, 32, 39, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od8_19 :
    m9t09_04bbabb_odBoxOk 8
      ⟨634, 635, 64, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od8_20 :
    m9t09_04bbabb_odBoxOk 8
      ⟨635, 636, 64, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od8_21 :
    m9t09_04bbabb_odBoxOk 8
      ⟨636, 637, 64, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od8_22 :
    m9t09_04bbabb_odBoxOk 8
      ⟨637, 638, 64, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od8_23 :
    m9t09_04bbabb_odBoxOk 8
      ⟨638, 639, 64, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od8_24 :
    m9t09_04bbabb_odBoxOk 8
      ⟨639, 640, 64, 39, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od8_25 :
    m9t09_04bbabb_odBoxOk 8
      ⟨640, 641, 64, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od8_26 :
    m9t09_04bbabb_odBoxOk 8
      ⟨641, 642, 64, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od8_27 :
    m9t09_04bbabb_odBoxOk 8
      ⟨642, 643, 64, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od8_28 :
    m9t09_04bbabb_odBoxOk 8
      ⟨643, 644, 64, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od8_29 :
    m9t09_04bbabb_odBoxOk 8
      ⟨644, 645, 64, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od8_30 :
    m9t09_04bbabb_odBoxOk 8
      ⟨645, 646, 64, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od8_31 :
    m9t09_04bbabb_odBoxOk 8
      ⟨646, 647, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od8_32 :
    m9t09_04bbabb_odBoxOk 8
      ⟨647, 648, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od8_33 :
    m9t09_04bbabb_odBoxOk 8
      ⟨648, 649, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od8_34 :
    m9t09_04bbabb_odBoxOk 8
      ⟨649, 650, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od8_35 :
    m9t09_04bbabb_odBoxOk 8
      ⟨325, 326, 32, 38, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od8_36 :
    m9t09_04bbabb_odBoxOk 8
      ⟨326, 327, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od8_37 :
    m9t09_04bbabb_odBoxOk 8
      ⟨327, 328, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od8_38 :
    m9t09_04bbabb_odBoxOk 8
      ⟨328, 329, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od8_39 :
    m9t09_04bbabb_odBoxOk 8
      ⟨329, 330, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od8_40 :
    m9t09_04bbabb_odBoxOk 8
      ⟨330, 331, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od8_41 :
    m9t09_04bbabb_odBoxOk 8
      ⟨331, 332, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od8_42 :
    m9t09_04bbabb_odBoxOk 8
      ⟨332, 333, 32, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od8_43 :
    m9t09_04bbabb_odBoxOk 8
      ⟨333, 334, 32, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od8_44 :
    m9t09_04bbabb_odBoxOk 8
      ⟨167, 168, 16, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od8_45 :
    m9t09_04bbabb_odBoxOk 8
      ⟨168, 169, 16, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od8_46 :
    m9t09_04bbabb_odBoxOk 8
      ⟨169, 170, 16, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od8_47 :
    m9t09_04bbabb_odBoxOk 8
      ⟨170, 171, 16, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od8_48 :
    m9t09_04bbabb_odBoxOk 8
      ⟨171, 172, 16, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od8_49 :
    m9t09_04bbabb_odBoxOk 8
      ⟨172, 173, 16, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od8_50 :
    m9t09_04bbabb_odBoxOk 8
      ⟨173, 174, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od8_51 :
    m9t09_04bbabb_odBoxOk 8
      ⟨174, 175, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od8_52 :
    m9t09_04bbabb_odBoxOk 8
      ⟨175, 176, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od8_53 :
    m9t09_04bbabb_odBoxOk 8
      ⟨176, 177, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od8_54 :
    m9t09_04bbabb_odBoxOk 8
      ⟨177, 178, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od8_55 :
    m9t09_04bbabb_odBoxOk 8
      ⟨178, 179, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od8_56 :
    m9t09_04bbabb_odBoxOk 8
      ⟨179, 181, 16, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od8_57 :
    m9t09_04bbabb_odBoxOk 8
      ⟨181, 183, 16, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od8_58 :
    m9t09_04bbabb_odBoxOk 8
      ⟨183, 185, 16, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od8_59 :
    m9t09_04bbabb_odBoxOk 8
      ⟨185, 187, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od8_60 :
    m9t09_04bbabb_odBoxOk 8
      ⟨187, 189, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od8_61 :
    m9t09_04bbabb_odBoxOk 8
      ⟨189, 191, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od8_62 :
    m9t09_04bbabb_odBoxOk 8
      ⟨191, 193, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od8_63 :
    m9t09_04bbabb_odBoxOk 8
      ⟨193, 195, 16, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od8_64 :
    m9t09_04bbabb_odBoxOk 8
      ⟨195, 197, 16, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od8_65 :
    m9t09_04bbabb_odBoxOk 8
      ⟨197, 199, 16, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od8_66 :
    m9t09_04bbabb_odBoxOk 8
      ⟨199, 201, 16, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od8_67 :
    m9t09_04bbabb_odBoxOk 8
      ⟨201, 203, 16, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od8_68 :
    m9t09_04bbabb_odBoxOk 8
      ⟨203, 205, 16, 36, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od8_69 :
    m9t09_04bbabb_odBoxOk 8
      ⟨205, 207, 16, 36, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od8_70 :
    m9t09_04bbabb_odBoxOk 8
      ⟨207, 211, 16, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od8_71 :
    m9t09_04bbabb_odBoxOk 8
      ⟨211, 215, 16, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od8_72 :
    m9t09_04bbabb_odBoxOk 8
      ⟨215, 219, 16, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od8_73 :
    m9t09_04bbabb_odBoxOk 8
      ⟨219, 223, 16, 35, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od8_74 :
    m9t09_04bbabb_odBoxOk 8
      ⟨223, 227, 16, 35, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od8_75 :
    m9t09_04bbabb_odBoxOk 8
      ⟨227, 231, 16, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od8_76 :
    m9t09_04bbabb_odBoxOk 8
      ⟨231, 235, 16, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od8_77 :
    m9t09_04bbabb_odBoxOk 8
      ⟨235, 239, 16, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od8_78 :
    m9t09_04bbabb_odBoxOk 8
      ⟨239, 243, 16, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od8_79 :
    m9t09_04bbabb_odBoxOk 8
      ⟨243, 247, 16, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od8_80 :
    m9t09_04bbabb_odBoxOk 8
      ⟨247, 251, 16, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od8_81 :
    m9t09_04bbabb_odBoxOk 8
      ⟨251, 255, 16, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od8_82 :
    m9t09_04bbabb_odBoxOk 8
      ⟨255, 259, 16, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od8_83 :
    m9t09_04bbabb_odBoxOk 8
      ⟨259, 267, 16, 32, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od8_84 :
    m9t09_04bbabb_odBoxOk 8
      ⟨267, 275, 16, 32, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od8_85 :
    m9t09_04bbabb_odBoxOk 8
      ⟨275, 283, 16, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od8_86 :
    m9t09_04bbabb_odBoxOk 8
      ⟨283, 291, 16, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od8_87 :
    m9t09_04bbabb_odBoxOk 8
      ⟨291, 299, 16, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od8_88 :
    m9t09_04bbabb_odBoxOk 8
      ⟨299, 307, 16, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od8_89 :
    m9t09_04bbabb_odBoxOk 8
      ⟨307, 315, 16, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od8_90 :
    m9t09_04bbabb_odBoxOk 8
      ⟨315, 323, 16, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od8_91 :
    m9t09_04bbabb_odBoxOk 8
      ⟨323, 331, 16, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od8_92 :
    m9t09_04bbabb_odBoxOk 8
      ⟨331, 339, 16, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od8_93 :
    m9t09_04bbabb_odBoxOk 8
      ⟨339, 347, 16, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od8_94 :
    m9t09_04bbabb_odBoxOk 8
      ⟨347, 355, 16, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od8_95 :
    m9t09_04bbabb_odBoxOk 8
      ⟨355, 363, 16, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od8_96 :
    m9t09_04bbabb_odBoxOk 8
      ⟨363, 371, 16, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od8_97 :
    m9t09_04bbabb_odBoxOk 8
      ⟨371, 387, 16, 25, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od8_98 :
    m9t09_04bbabb_odBoxOk 8
      ⟨387, 403, 16, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od8_99 :
    m9t09_04bbabb_odBoxOk 8
      ⟨403, 419, 16, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od8_100 :
    m9t09_04bbabb_odBoxOk 8
      ⟨419, 435, 16, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od8_101 :
    m9t09_04bbabb_odBoxOk 8
      ⟨435, 451, 16, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od8_102 :
    m9t09_04bbabb_odBoxOk 8
      ⟨451, 467, 16, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od8_103 :
    m9t09_04bbabb_odBoxOk 8
      ⟨467, 483, 16, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od8_104 :
    m9t09_04bbabb_odBoxOk 8
      ⟨483, 499, 16, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od8_105 :
    m9t09_04bbabb_odBoxOk 8
      ⟨499, 515, 16, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od8_106 :
    m9t09_04bbabb_odBoxOk 8
      ⟨515, 531, 16, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od8_107 :
    m9t09_04bbabb_odBoxOk 8
      ⟨531, 547, 16, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od8_108 :
    m9t09_04bbabb_odBoxOk 8
      ⟨547, 563, 16, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od8_109 :
    m9t09_04bbabb_odBoxOk 8
      ⟨563, 579, 16, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od8_110 :
    m9t09_04bbabb_odBoxOk 8
      ⟨579, 595, 16, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od8_111 :
    m9t09_04bbabb_odBoxOk 8
      ⟨595, 611, 16, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od8_112 :
    m9t09_04bbabb_odBoxOk 8
      ⟨611, 643, 16, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od8_113 :
    m9t09_04bbabb_odBoxOk 8
      ⟨643, 675, 16, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od8_114 :
    m9t09_04bbabb_odBoxOk 8
      ⟨675, 707, 16, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od8_115 :
    m9t09_04bbabb_odBoxOk 8
      ⟨1414, 1475, 32, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od8_116 :
    m9t09_04bbabb_odBoxOk 8
      ⟨1475, 1536, 32, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od8_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t09_04bbabb_pPos m9t09_04bbabb_pNeg m9t09_04bbabb_pPosCol m9t09_04bbabb_pNegCol
      4135 4136 11201 11202 8000 8
      48 1
      187 16 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t09_04bbabb_pPos m9t09_04bbabb_pNeg m9t09_04bbabb_pPosCol m9t09_04bbabb_pNegCol
      4135 4136 11201 11202 8000 8
      48 1
      9 1 (m9t09_04bbabb_od8_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od8_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od8_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od8_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od8_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od8_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od8_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od8_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od8_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od8_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od8_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od8_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od8_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od8_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od8_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od8_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od8_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od8_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od8_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od8_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od8_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od8_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od8_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od8_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od8_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od8_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od8_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od8_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od8_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od8_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od8_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od8_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od8_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od8_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od8_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od8_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od8_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od8_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od8_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od8_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od8_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od8_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od8_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od8_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od8_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od8_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od8_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od8_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od8_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od8_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od8_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od8_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od8_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od8_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od8_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od8_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od8_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od8_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od8_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od8_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od8_59 <|
  hr
private theorem m9t09_04bbabb_od8_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t09_04bbabb_pPos m9t09_04bbabb_pNeg m9t09_04bbabb_pPosCol m9t09_04bbabb_pNegCol
      4135 4136 11201 11202 8000 8
      48 1
      187 16 m9t09_04bbabb_od8_boxes_c1 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od8_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od8_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od8_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od8_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od8_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od8_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od8_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od8_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od8_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od8_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od8_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od8_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od8_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od8_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od8_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od8_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od8_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od8_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od8_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od8_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od8_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od8_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od8_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od8_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od8_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od8_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od8_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od8_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od8_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od8_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od8_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od8_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od8_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od8_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od8_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od8_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od8_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od8_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od8_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od8_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od8_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od8_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od8_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od8_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od8_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od8_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od8_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od8_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od8_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od8_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od8_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od8_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od8_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od8_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od8_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od8_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od8_116 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m9t09_04bbabb_od8_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t09_04bbabb_pPos m9t09_04bbabb_pNeg m9t09_04bbabb_pPosCol m9t09_04bbabb_pNegCol
      4135 4136 11201 11202 8000 8
      48 1
      9 1 m9t09_04bbabb_od8_boxes = true :=
  m9t09_04bbabb_od8_ok_s0 <|
  m9t09_04bbabb_od8_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
