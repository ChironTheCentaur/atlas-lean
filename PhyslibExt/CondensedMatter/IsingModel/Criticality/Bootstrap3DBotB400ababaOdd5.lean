/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB400ababaCore

/-!
# Mixed Odd Chunk 5 for `[0.51805,0.5184]x[1.32,1.320625]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [5..5]` for `b4_00ababa` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b4_00ababa_od5_0 :
    b4_00ababa_odBoxOk 5
      ⟨96, 97, 16, 42, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od5_1 :
    b4_00ababa_odBoxOk 5
      ⟨97, 98, 16, 42, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od5_2 :
    b4_00ababa_odBoxOk 5
      ⟨98, 99, 16, 42, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od5_3 :
    b4_00ababa_odBoxOk 5
      ⟨99, 100, 16, 42, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od5_4 :
    b4_00ababa_odBoxOk 5
      ⟨100, 101, 16, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od5_5 :
    b4_00ababa_odBoxOk 5
      ⟨202, 203, 32, 42, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od5_6 :
    b4_00ababa_odBoxOk 5
      ⟨203, 204, 32, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od5_7 :
    b4_00ababa_odBoxOk 5
      ⟨204, 205, 32, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od5_8 :
    b4_00ababa_odBoxOk 5
      ⟨205, 206, 32, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od5_9 :
    b4_00ababa_odBoxOk 5
      ⟨206, 207, 32, 42, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od5_10 :
    b4_00ababa_odBoxOk 5
      ⟨414, 415, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od5_11 :
    b4_00ababa_odBoxOk 5
      ⟨415, 416, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od5_12 :
    b4_00ababa_odBoxOk 5
      ⟨416, 417, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od5_13 :
    b4_00ababa_odBoxOk 5
      ⟨417, 418, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od5_14 :
    b4_00ababa_odBoxOk 5
      ⟨418, 419, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od5_15 :
    b4_00ababa_odBoxOk 5
      ⟨419, 420, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od5_16 :
    b4_00ababa_odBoxOk 5
      ⟨420, 421, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od5_17 :
    b4_00ababa_odBoxOk 5
      ⟨421, 422, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od5_18 :
    b4_00ababa_odBoxOk 5
      ⟨211, 212, 32, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od5_19 :
    b4_00ababa_odBoxOk 5
      ⟨212, 213, 32, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od5_20 :
    b4_00ababa_odBoxOk 5
      ⟨213, 214, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od5_21 :
    b4_00ababa_odBoxOk 5
      ⟨214, 215, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od5_22 :
    b4_00ababa_odBoxOk 5
      ⟨215, 216, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od5_23 :
    b4_00ababa_odBoxOk 5
      ⟨216, 217, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od5_24 :
    b4_00ababa_odBoxOk 5
      ⟨217, 218, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od5_25 :
    b4_00ababa_odBoxOk 5
      ⟨218, 219, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od5_26 :
    b4_00ababa_odBoxOk 5
      ⟨219, 220, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od5_27 :
    b4_00ababa_odBoxOk 5
      ⟨220, 221, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od5_28 :
    b4_00ababa_odBoxOk 5
      ⟨221, 223, 32, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od5_29 :
    b4_00ababa_odBoxOk 5
      ⟨223, 225, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od5_30 :
    b4_00ababa_odBoxOk 5
      ⟨225, 227, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od5_31 :
    b4_00ababa_odBoxOk 5
      ⟨227, 229, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od5_32 :
    b4_00ababa_odBoxOk 5
      ⟨229, 231, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od5_33 :
    b4_00ababa_odBoxOk 5
      ⟨231, 233, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od5_34 :
    b4_00ababa_odBoxOk 5
      ⟨233, 235, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od5_35 :
    b4_00ababa_odBoxOk 5
      ⟨235, 237, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od5_36 :
    b4_00ababa_odBoxOk 5
      ⟨237, 239, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od5_37 :
    b4_00ababa_odBoxOk 5
      ⟨239, 241, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od5_38 :
    b4_00ababa_odBoxOk 5
      ⟨241, 243, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od5_39 :
    b4_00ababa_odBoxOk 5
      ⟨243, 245, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od5_40 :
    b4_00ababa_odBoxOk 5
      ⟨245, 247, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od5_41 :
    b4_00ababa_odBoxOk 5
      ⟨247, 249, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od5_42 :
    b4_00ababa_odBoxOk 5
      ⟨249, 251, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od5_43 :
    b4_00ababa_odBoxOk 5
      ⟨251, 253, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od5_44 :
    b4_00ababa_odBoxOk 5
      ⟨253, 255, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od5_45 :
    b4_00ababa_odBoxOk 5
      ⟨255, 257, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od5_46 :
    b4_00ababa_odBoxOk 5
      ⟨257, 259, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od5_47 :
    b4_00ababa_odBoxOk 5
      ⟨259, 261, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od5_48 :
    b4_00ababa_odBoxOk 5
      ⟨261, 263, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od5_49 :
    b4_00ababa_odBoxOk 5
      ⟨263, 265, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od5_50 :
    b4_00ababa_odBoxOk 5
      ⟨265, 267, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od5_51 :
    b4_00ababa_odBoxOk 5
      ⟨267, 269, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od5_52 :
    b4_00ababa_odBoxOk 5
      ⟨269, 271, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od5_53 :
    b4_00ababa_odBoxOk 5
      ⟨271, 273, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od5_54 :
    b4_00ababa_odBoxOk 5
      ⟨273, 275, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od5_55 :
    b4_00ababa_odBoxOk 5
      ⟨275, 277, 32, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od5_56 :
    b4_00ababa_odBoxOk 5
      ⟨277, 279, 32, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od5_57 :
    b4_00ababa_odBoxOk 5
      ⟨279, 281, 32, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od5_58 :
    b4_00ababa_odBoxOk 5
      ⟨281, 283, 32, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od5_59 :
    b4_00ababa_odBoxOk 5
      ⟨283, 285, 32, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od5_60 :
    b4_00ababa_odBoxOk 5
      ⟨285, 287, 32, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od5_61 :
    b4_00ababa_odBoxOk 5
      ⟨287, 291, 32, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od5_62 :
    b4_00ababa_odBoxOk 5
      ⟨291, 295, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od5_63 :
    b4_00ababa_odBoxOk 5
      ⟨295, 299, 32, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od5_64 :
    b4_00ababa_odBoxOk 5
      ⟨299, 303, 32, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od5_65 :
    b4_00ababa_odBoxOk 5
      ⟨303, 307, 32, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od5_66 :
    b4_00ababa_odBoxOk 5
      ⟨307, 311, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od5_67 :
    b4_00ababa_odBoxOk 5
      ⟨311, 315, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od5_68 :
    b4_00ababa_odBoxOk 5
      ⟨315, 319, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od5_69 :
    b4_00ababa_odBoxOk 5
      ⟨319, 323, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od5_70 :
    b4_00ababa_odBoxOk 5
      ⟨323, 327, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od5_71 :
    b4_00ababa_odBoxOk 5
      ⟨327, 331, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od5_72 :
    b4_00ababa_odBoxOk 5
      ⟨331, 335, 32, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od5_73 :
    b4_00ababa_odBoxOk 5
      ⟨335, 343, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od5_74 :
    b4_00ababa_odBoxOk 5
      ⟨343, 351, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od5_75 :
    b4_00ababa_odBoxOk 5
      ⟨351, 359, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od5_76 :
    b4_00ababa_odBoxOk 5
      ⟨359, 367, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od5_77 :
    b4_00ababa_odBoxOk 5
      ⟨367, 375, 32, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od5_78 :
    b4_00ababa_odBoxOk 5
      ⟨375, 383, 32, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od5_79 :
    b4_00ababa_odBoxOk 5
      ⟨383, 391, 32, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od5_80 :
    b4_00ababa_odBoxOk 5
      ⟨391, 399, 32, 36, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od5_81 :
    b4_00ababa_odBoxOk 5
      ⟨399, 407, 32, 36, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od5_82 :
    b4_00ababa_odBoxOk 5
      ⟨407, 415, 32, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od5_83 :
    b4_00ababa_odBoxOk 5
      ⟨415, 423, 32, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od5_84 :
    b4_00ababa_odBoxOk 5
      ⟨423, 439, 32, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od5_85 :
    b4_00ababa_odBoxOk 5
      ⟨439, 455, 32, 35, 9, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od5_86 :
    b4_00ababa_odBoxOk 5
      ⟨455, 471, 32, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od5_87 :
    b4_00ababa_odBoxOk 5
      ⟨471, 487, 32, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od5_88 :
    b4_00ababa_odBoxOk 5
      ⟨487, 503, 32, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od5_89 :
    b4_00ababa_odBoxOk 5
      ⟨503, 519, 32, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od5_90 :
    b4_00ababa_odBoxOk 5
      ⟨519, 535, 32, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od5_91 :
    b4_00ababa_odBoxOk 5
      ⟨535, 551, 32, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od5_92 :
    b4_00ababa_odBoxOk 5
      ⟨551, 567, 32, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od5_93 :
    b4_00ababa_odBoxOk 5
      ⟨567, 583, 32, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od5_94 :
    b4_00ababa_odBoxOk 5
      ⟨583, 615, 32, 30, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od5_95 :
    b4_00ababa_odBoxOk 5
      ⟨615, 647, 32, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od5_96 :
    b4_00ababa_odBoxOk 5
      ⟨647, 679, 32, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od5_97 :
    b4_00ababa_odBoxOk 5
      ⟨679, 711, 32, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od5_98 :
    b4_00ababa_odBoxOk 5
      ⟨711, 743, 32, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od5_99 :
    b4_00ababa_odBoxOk 5
      ⟨743, 775, 32, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od5_100 :
    b4_00ababa_odBoxOk 5
      ⟨775, 807, 32, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od5_101 :
    b4_00ababa_odBoxOk 5
      ⟨807, 839, 32, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od5_102 :
    b4_00ababa_odBoxOk 5
      ⟨839, 871, 32, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od5_103 :
    b4_00ababa_odBoxOk 5
      ⟨871, 935, 32, 21, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od5_104 :
    b4_00ababa_odBoxOk 5
      ⟨935, 999, 32, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od5_105 :
    b4_00ababa_odBoxOk 5
      ⟨999, 1063, 32, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od5_106 :
    b4_00ababa_odBoxOk 5
      ⟨1063, 1127, 32, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od5_107 :
    b4_00ababa_odBoxOk 5
      ⟨1127, 1191, 32, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od5_108 :
    b4_00ababa_odBoxOk 5
      ⟨1191, 1255, 32, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od5_109 :
    b4_00ababa_odBoxOk 5
      ⟨1255, 1319, 32, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od5_110 :
    b4_00ababa_odBoxOk 5
      ⟨1319, 1383, 32, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od5_111 :
    b4_00ababa_odBoxOk 5
      ⟨1383, 1447, 32, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od5_112 :
    b4_00ababa_odBoxOk 5
      ⟨1447, 1536, 32, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od5_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_00ababa_pPos b4_00ababa_pNeg b4_00ababa_pPosCol b4_00ababa_pNegCol
      20722 20736 52800 52825 40000 5
      48 1
      285 32 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_00ababa_pPos b4_00ababa_pNeg b4_00ababa_pPosCol b4_00ababa_pNegCol
      20722 20736 52800 52825 40000 5
      48 1
      6 1 (b4_00ababa_od5_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od5_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od5_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od5_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od5_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od5_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od5_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od5_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od5_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od5_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od5_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od5_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od5_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od5_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od5_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od5_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od5_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od5_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od5_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od5_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od5_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od5_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od5_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od5_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od5_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od5_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od5_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od5_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od5_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od5_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od5_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od5_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od5_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od5_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od5_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od5_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od5_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od5_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od5_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od5_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od5_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od5_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od5_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od5_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od5_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od5_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od5_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od5_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od5_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od5_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od5_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od5_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od5_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od5_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od5_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od5_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od5_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od5_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od5_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od5_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od5_59 <|
  hr
private theorem b4_00ababa_od5_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_00ababa_pPos b4_00ababa_pNeg b4_00ababa_pPosCol b4_00ababa_pNegCol
      20722 20736 52800 52825 40000 5
      48 1
      285 32 b4_00ababa_od5_boxes_c1 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od5_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od5_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od5_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od5_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od5_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od5_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od5_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od5_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od5_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od5_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od5_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od5_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od5_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od5_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od5_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od5_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od5_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od5_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od5_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od5_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od5_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od5_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od5_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od5_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od5_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od5_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od5_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od5_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od5_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od5_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od5_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od5_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od5_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od5_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od5_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od5_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od5_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od5_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od5_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od5_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od5_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od5_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od5_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od5_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od5_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od5_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od5_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od5_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od5_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od5_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od5_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od5_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od5_112 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem b4_00ababa_od5_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_00ababa_pPos b4_00ababa_pNeg b4_00ababa_pPosCol b4_00ababa_pNegCol
      20722 20736 52800 52825 40000 5
      48 1
      6 1 b4_00ababa_od5_boxes = true :=
  b4_00ababa_od5_ok_s0 <|
  b4_00ababa_od5_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
