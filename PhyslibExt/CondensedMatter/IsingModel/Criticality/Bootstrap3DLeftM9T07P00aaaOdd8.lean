/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T07P00aaaCore

/-!
# Mixed Odd Chunk 8 for `[0.515,0.51525]x[1.3965,1.39675]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [8..8]` for `m9t07p_00aaa` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9t07p_00aaa_od8_0 :
    m9t07p_00aaa_odBoxOk 8
      ⟨72, 73, 8, 39, 7, 1, true⟩ = true := by
  decide +kernel
private theorem m9t07p_00aaa_od8_1 :
    m9t07p_00aaa_odBoxOk 8
      ⟨73, 74, 8, 39, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m9t07p_00aaa_od8_2 :
    m9t07p_00aaa_odBoxOk 8
      ⟨74, 75, 8, 39, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m9t07p_00aaa_od8_3 :
    m9t07p_00aaa_odBoxOk 8
      ⟨75, 76, 8, 39, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9t07p_00aaa_od8_4 :
    m9t07p_00aaa_odBoxOk 8
      ⟨152, 153, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_00aaa_od8_5 :
    m9t07p_00aaa_odBoxOk 8
      ⟨153, 154, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_00aaa_od8_6 :
    m9t07p_00aaa_odBoxOk 8
      ⟨154, 155, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_00aaa_od8_7 :
    m9t07p_00aaa_odBoxOk 8
      ⟨155, 156, 16, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_00aaa_od8_8 :
    m9t07p_00aaa_odBoxOk 8
      ⟨156, 157, 16, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_00aaa_od8_9 :
    m9t07p_00aaa_odBoxOk 8
      ⟨157, 158, 16, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_00aaa_od8_10 :
    m9t07p_00aaa_odBoxOk 8
      ⟨316, 317, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_00aaa_od8_11 :
    m9t07p_00aaa_odBoxOk 8
      ⟨317, 318, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_00aaa_od8_12 :
    m9t07p_00aaa_odBoxOk 8
      ⟨318, 319, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_00aaa_od8_13 :
    m9t07p_00aaa_odBoxOk 8
      ⟨319, 320, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_00aaa_od8_14 :
    m9t07p_00aaa_odBoxOk 8
      ⟨320, 321, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_00aaa_od8_15 :
    m9t07p_00aaa_odBoxOk 8
      ⟨321, 322, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_00aaa_od8_16 :
    m9t07p_00aaa_odBoxOk 8
      ⟨322, 323, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_00aaa_od8_17 :
    m9t07p_00aaa_odBoxOk 8
      ⟨323, 324, 32, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_00aaa_od8_18 :
    m9t07p_00aaa_odBoxOk 8
      ⟨324, 325, 32, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_00aaa_od8_19 :
    m9t07p_00aaa_odBoxOk 8
      ⟨325, 326, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_00aaa_od8_20 :
    m9t07p_00aaa_odBoxOk 8
      ⟨326, 327, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_00aaa_od8_21 :
    m9t07p_00aaa_odBoxOk 8
      ⟨327, 328, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_00aaa_od8_22 :
    m9t07p_00aaa_odBoxOk 8
      ⟨328, 329, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_00aaa_od8_23 :
    m9t07p_00aaa_odBoxOk 8
      ⟨329, 330, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_00aaa_od8_24 :
    m9t07p_00aaa_odBoxOk 8
      ⟨330, 331, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_00aaa_od8_25 :
    m9t07p_00aaa_odBoxOk 8
      ⟨331, 332, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_00aaa_od8_26 :
    m9t07p_00aaa_odBoxOk 8
      ⟨166, 167, 16, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_00aaa_od8_27 :
    m9t07p_00aaa_odBoxOk 8
      ⟨167, 168, 16, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_00aaa_od8_28 :
    m9t07p_00aaa_odBoxOk 8
      ⟨168, 169, 16, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_00aaa_od8_29 :
    m9t07p_00aaa_odBoxOk 8
      ⟨169, 170, 16, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_00aaa_od8_30 :
    m9t07p_00aaa_odBoxOk 8
      ⟨170, 171, 16, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_00aaa_od8_31 :
    m9t07p_00aaa_odBoxOk 8
      ⟨171, 172, 16, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_00aaa_od8_32 :
    m9t07p_00aaa_odBoxOk 8
      ⟨172, 173, 16, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_00aaa_od8_33 :
    m9t07p_00aaa_odBoxOk 8
      ⟨173, 174, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_00aaa_od8_34 :
    m9t07p_00aaa_odBoxOk 8
      ⟨174, 175, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_00aaa_od8_35 :
    m9t07p_00aaa_odBoxOk 8
      ⟨175, 176, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_00aaa_od8_36 :
    m9t07p_00aaa_odBoxOk 8
      ⟨176, 177, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_00aaa_od8_37 :
    m9t07p_00aaa_odBoxOk 8
      ⟨177, 178, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_00aaa_od8_38 :
    m9t07p_00aaa_odBoxOk 8
      ⟨178, 179, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_00aaa_od8_39 :
    m9t07p_00aaa_odBoxOk 8
      ⟨179, 181, 16, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_00aaa_od8_40 :
    m9t07p_00aaa_odBoxOk 8
      ⟨181, 183, 16, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_00aaa_od8_41 :
    m9t07p_00aaa_odBoxOk 8
      ⟨183, 185, 16, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_00aaa_od8_42 :
    m9t07p_00aaa_odBoxOk 8
      ⟨185, 187, 16, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_00aaa_od8_43 :
    m9t07p_00aaa_odBoxOk 8
      ⟨187, 189, 16, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_00aaa_od8_44 :
    m9t07p_00aaa_odBoxOk 8
      ⟨189, 191, 16, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_00aaa_od8_45 :
    m9t07p_00aaa_odBoxOk 8
      ⟨191, 193, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_00aaa_od8_46 :
    m9t07p_00aaa_odBoxOk 8
      ⟨193, 195, 16, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_00aaa_od8_47 :
    m9t07p_00aaa_odBoxOk 8
      ⟨195, 197, 16, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_00aaa_od8_48 :
    m9t07p_00aaa_odBoxOk 8
      ⟨197, 199, 16, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_00aaa_od8_49 :
    m9t07p_00aaa_odBoxOk 8
      ⟨199, 201, 16, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_00aaa_od8_50 :
    m9t07p_00aaa_odBoxOk 8
      ⟨201, 203, 16, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_00aaa_od8_51 :
    m9t07p_00aaa_odBoxOk 8
      ⟨203, 205, 16, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_00aaa_od8_52 :
    m9t07p_00aaa_odBoxOk 8
      ⟨205, 207, 16, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_00aaa_od8_53 :
    m9t07p_00aaa_odBoxOk 8
      ⟨207, 209, 16, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_00aaa_od8_54 :
    m9t07p_00aaa_odBoxOk 8
      ⟨209, 211, 16, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_00aaa_od8_55 :
    m9t07p_00aaa_odBoxOk 8
      ⟨211, 213, 16, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_00aaa_od8_56 :
    m9t07p_00aaa_odBoxOk 8
      ⟨213, 215, 16, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_00aaa_od8_57 :
    m9t07p_00aaa_odBoxOk 8
      ⟨215, 217, 16, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_00aaa_od8_58 :
    m9t07p_00aaa_odBoxOk 8
      ⟨217, 219, 16, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_00aaa_od8_59 :
    m9t07p_00aaa_odBoxOk 8
      ⟨219, 221, 16, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_00aaa_od8_60 :
    m9t07p_00aaa_odBoxOk 8
      ⟨221, 223, 16, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_00aaa_od8_61 :
    m9t07p_00aaa_odBoxOk 8
      ⟨223, 225, 16, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_00aaa_od8_62 :
    m9t07p_00aaa_odBoxOk 8
      ⟨225, 229, 16, 34, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_00aaa_od8_63 :
    m9t07p_00aaa_odBoxOk 8
      ⟨229, 233, 16, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_00aaa_od8_64 :
    m9t07p_00aaa_odBoxOk 8
      ⟨233, 237, 16, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_00aaa_od8_65 :
    m9t07p_00aaa_odBoxOk 8
      ⟨237, 241, 16, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_00aaa_od8_66 :
    m9t07p_00aaa_odBoxOk 8
      ⟨241, 245, 16, 33, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_00aaa_od8_67 :
    m9t07p_00aaa_odBoxOk 8
      ⟨245, 249, 16, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_00aaa_od8_68 :
    m9t07p_00aaa_odBoxOk 8
      ⟨249, 253, 16, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_00aaa_od8_69 :
    m9t07p_00aaa_odBoxOk 8
      ⟨253, 257, 16, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_00aaa_od8_70 :
    m9t07p_00aaa_odBoxOk 8
      ⟨257, 261, 16, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_00aaa_od8_71 :
    m9t07p_00aaa_odBoxOk 8
      ⟨261, 265, 16, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_00aaa_od8_72 :
    m9t07p_00aaa_odBoxOk 8
      ⟨265, 269, 16, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_00aaa_od8_73 :
    m9t07p_00aaa_odBoxOk 8
      ⟨269, 273, 16, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_00aaa_od8_74 :
    m9t07p_00aaa_odBoxOk 8
      ⟨273, 281, 16, 31, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_00aaa_od8_75 :
    m9t07p_00aaa_odBoxOk 8
      ⟨281, 289, 16, 31, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_00aaa_od8_76 :
    m9t07p_00aaa_odBoxOk 8
      ⟨289, 297, 16, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_00aaa_od8_77 :
    m9t07p_00aaa_odBoxOk 8
      ⟨297, 305, 16, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_00aaa_od8_78 :
    m9t07p_00aaa_odBoxOk 8
      ⟨305, 313, 16, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_00aaa_od8_79 :
    m9t07p_00aaa_odBoxOk 8
      ⟨313, 321, 16, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_00aaa_od8_80 :
    m9t07p_00aaa_odBoxOk 8
      ⟨321, 329, 16, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_00aaa_od8_81 :
    m9t07p_00aaa_odBoxOk 8
      ⟨329, 337, 16, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_00aaa_od8_82 :
    m9t07p_00aaa_odBoxOk 8
      ⟨337, 345, 16, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_00aaa_od8_83 :
    m9t07p_00aaa_odBoxOk 8
      ⟨345, 353, 16, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_00aaa_od8_84 :
    m9t07p_00aaa_odBoxOk 8
      ⟨353, 361, 16, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_00aaa_od8_85 :
    m9t07p_00aaa_odBoxOk 8
      ⟨361, 369, 16, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_00aaa_od8_86 :
    m9t07p_00aaa_odBoxOk 8
      ⟨369, 385, 16, 25, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_00aaa_od8_87 :
    m9t07p_00aaa_odBoxOk 8
      ⟨385, 401, 16, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_00aaa_od8_88 :
    m9t07p_00aaa_odBoxOk 8
      ⟨401, 417, 16, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_00aaa_od8_89 :
    m9t07p_00aaa_odBoxOk 8
      ⟨417, 433, 16, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_00aaa_od8_90 :
    m9t07p_00aaa_odBoxOk 8
      ⟨433, 449, 16, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_00aaa_od8_91 :
    m9t07p_00aaa_odBoxOk 8
      ⟨449, 465, 16, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_00aaa_od8_92 :
    m9t07p_00aaa_odBoxOk 8
      ⟨465, 481, 16, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_00aaa_od8_93 :
    m9t07p_00aaa_odBoxOk 8
      ⟨481, 497, 16, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_00aaa_od8_94 :
    m9t07p_00aaa_odBoxOk 8
      ⟨497, 513, 16, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_00aaa_od8_95 :
    m9t07p_00aaa_odBoxOk 8
      ⟨513, 529, 16, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_00aaa_od8_96 :
    m9t07p_00aaa_odBoxOk 8
      ⟨529, 545, 16, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_00aaa_od8_97 :
    m9t07p_00aaa_odBoxOk 8
      ⟨545, 561, 16, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_00aaa_od8_98 :
    m9t07p_00aaa_odBoxOk 8
      ⟨561, 577, 16, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_00aaa_od8_99 :
    m9t07p_00aaa_odBoxOk 8
      ⟨577, 593, 16, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_00aaa_od8_100 :
    m9t07p_00aaa_odBoxOk 8
      ⟨593, 625, 16, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_00aaa_od8_101 :
    m9t07p_00aaa_odBoxOk 8
      ⟨625, 657, 16, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_00aaa_od8_102 :
    m9t07p_00aaa_odBoxOk 8
      ⟨657, 689, 16, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_00aaa_od8_103 :
    m9t07p_00aaa_odBoxOk 8
      ⟨689, 721, 16, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_00aaa_od8_104 :
    m9t07p_00aaa_odBoxOk 8
      ⟨1442, 1489, 32, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_00aaa_od8_105 :
    m9t07p_00aaa_odBoxOk 8
      ⟨1489, 1536, 32, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_00aaa_od8_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07p_00aaa_pPos m9t07p_00aaa_pNeg m9t07p_00aaa_pPosCol m9t07p_00aaa_pNegCol
      2060 2061 5586 5587 4000 8
      48 1
      221 16 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07p_00aaa_pPos m9t07p_00aaa_pNeg m9t07p_00aaa_pPosCol m9t07p_00aaa_pNegCol
      2060 2061 5586 5587 4000 8
      48 1
      9 1 (m9t07p_00aaa_od8_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_00aaa_od8_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_00aaa_od8_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_00aaa_od8_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_00aaa_od8_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_00aaa_od8_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_00aaa_od8_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_00aaa_od8_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_00aaa_od8_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_00aaa_od8_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_00aaa_od8_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_00aaa_od8_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_00aaa_od8_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_00aaa_od8_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_00aaa_od8_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_00aaa_od8_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_00aaa_od8_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_00aaa_od8_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_00aaa_od8_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_00aaa_od8_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_00aaa_od8_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_00aaa_od8_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_00aaa_od8_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_00aaa_od8_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_00aaa_od8_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_00aaa_od8_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_00aaa_od8_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_00aaa_od8_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_00aaa_od8_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_00aaa_od8_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_00aaa_od8_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_00aaa_od8_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_00aaa_od8_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_00aaa_od8_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_00aaa_od8_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_00aaa_od8_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_00aaa_od8_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_00aaa_od8_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_00aaa_od8_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_00aaa_od8_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_00aaa_od8_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_00aaa_od8_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_00aaa_od8_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_00aaa_od8_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_00aaa_od8_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_00aaa_od8_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_00aaa_od8_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_00aaa_od8_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_00aaa_od8_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_00aaa_od8_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_00aaa_od8_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_00aaa_od8_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_00aaa_od8_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_00aaa_od8_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_00aaa_od8_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_00aaa_od8_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_00aaa_od8_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_00aaa_od8_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_00aaa_od8_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_00aaa_od8_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_00aaa_od8_59 <|
  hr
private theorem m9t07p_00aaa_od8_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07p_00aaa_pPos m9t07p_00aaa_pNeg m9t07p_00aaa_pPosCol m9t07p_00aaa_pNegCol
      2060 2061 5586 5587 4000 8
      48 1
      221 16 m9t07p_00aaa_od8_boxes_c1 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_00aaa_od8_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_00aaa_od8_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_00aaa_od8_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_00aaa_od8_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_00aaa_od8_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_00aaa_od8_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_00aaa_od8_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_00aaa_od8_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_00aaa_od8_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_00aaa_od8_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_00aaa_od8_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_00aaa_od8_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_00aaa_od8_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_00aaa_od8_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_00aaa_od8_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_00aaa_od8_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_00aaa_od8_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_00aaa_od8_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_00aaa_od8_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_00aaa_od8_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_00aaa_od8_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_00aaa_od8_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_00aaa_od8_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_00aaa_od8_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_00aaa_od8_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_00aaa_od8_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_00aaa_od8_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_00aaa_od8_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_00aaa_od8_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_00aaa_od8_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_00aaa_od8_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_00aaa_od8_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_00aaa_od8_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_00aaa_od8_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_00aaa_od8_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_00aaa_od8_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_00aaa_od8_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_00aaa_od8_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_00aaa_od8_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_00aaa_od8_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_00aaa_od8_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_00aaa_od8_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_00aaa_od8_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_00aaa_od8_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_00aaa_od8_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_00aaa_od8_105 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m9t07p_00aaa_od8_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07p_00aaa_pPos m9t07p_00aaa_pNeg m9t07p_00aaa_pPosCol m9t07p_00aaa_pNegCol
      2060 2061 5586 5587 4000 8
      48 1
      9 1 m9t07p_00aaa_od8_boxes = true :=
  m9t07p_00aaa_od8_ok_s0 <|
  m9t07p_00aaa_od8_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
