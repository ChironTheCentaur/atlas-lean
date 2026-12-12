/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7A28bbbaCore

/-!
# Mixed Odd Chunk 4 for `[0.51425,0.514625]x[1.25375,1.255]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [4..4]` for `m7a_28bbba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m7a_28bbba_od4_0 :
    m7a_28bbba_odBoxOk 4
      ⟨80, 81, 16, 43, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_28bbba_od4_1 :
    m7a_28bbba_odBoxOk 4
      ⟨81, 82, 16, 43, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_28bbba_od4_2 :
    m7a_28bbba_odBoxOk 4
      ⟨82, 83, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_28bbba_od4_3 :
    m7a_28bbba_odBoxOk 4
      ⟨83, 85, 16, 43, 12, 4, true⟩ = true := by
  decide +kernel
private theorem m7a_28bbba_od4_4 :
    m7a_28bbba_odBoxOk 4
      ⟨85, 86, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_28bbba_od4_5 :
    m7a_28bbba_odBoxOk 4
      ⟨86, 87, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_28bbba_od4_6 :
    m7a_28bbba_odBoxOk 4
      ⟨87, 88, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_28bbba_od4_7 :
    m7a_28bbba_odBoxOk 4
      ⟨88, 89, 16, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_28bbba_od4_8 :
    m7a_28bbba_odBoxOk 4
      ⟨89, 90, 16, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_28bbba_od4_9 :
    m7a_28bbba_odBoxOk 4
      ⟨90, 91, 16, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_28bbba_od4_10 :
    m7a_28bbba_odBoxOk 4
      ⟨91, 92, 16, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_28bbba_od4_11 :
    m7a_28bbba_odBoxOk 4
      ⟨92, 93, 16, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_28bbba_od4_12 :
    m7a_28bbba_odBoxOk 4
      ⟨186, 187, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_28bbba_od4_13 :
    m7a_28bbba_odBoxOk 4
      ⟨187, 188, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_28bbba_od4_14 :
    m7a_28bbba_odBoxOk 4
      ⟨188, 189, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_28bbba_od4_15 :
    m7a_28bbba_odBoxOk 4
      ⟨189, 190, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_28bbba_od4_16 :
    m7a_28bbba_odBoxOk 4
      ⟨190, 191, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_28bbba_od4_17 :
    m7a_28bbba_odBoxOk 4
      ⟨191, 192, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_28bbba_od4_18 :
    m7a_28bbba_odBoxOk 4
      ⟨96, 97, 16, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_28bbba_od4_19 :
    m7a_28bbba_odBoxOk 4
      ⟨97, 98, 16, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_28bbba_od4_20 :
    m7a_28bbba_odBoxOk 4
      ⟨98, 99, 16, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_28bbba_od4_21 :
    m7a_28bbba_odBoxOk 4
      ⟨99, 100, 16, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_28bbba_od4_22 :
    m7a_28bbba_odBoxOk 4
      ⟨100, 101, 16, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_28bbba_od4_23 :
    m7a_28bbba_odBoxOk 4
      ⟨101, 102, 16, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_28bbba_od4_24 :
    m7a_28bbba_odBoxOk 4
      ⟨102, 103, 16, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_28bbba_od4_25 :
    m7a_28bbba_odBoxOk 4
      ⟨103, 105, 16, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_28bbba_od4_26 :
    m7a_28bbba_odBoxOk 4
      ⟨105, 107, 16, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_28bbba_od4_27 :
    m7a_28bbba_odBoxOk 4
      ⟨107, 109, 16, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_28bbba_od4_28 :
    m7a_28bbba_odBoxOk 4
      ⟨109, 111, 16, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_28bbba_od4_29 :
    m7a_28bbba_odBoxOk 4
      ⟨111, 113, 16, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_28bbba_od4_30 :
    m7a_28bbba_odBoxOk 4
      ⟨113, 115, 16, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_28bbba_od4_31 :
    m7a_28bbba_odBoxOk 4
      ⟨115, 117, 16, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_28bbba_od4_32 :
    m7a_28bbba_odBoxOk 4
      ⟨117, 119, 16, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_28bbba_od4_33 :
    m7a_28bbba_odBoxOk 4
      ⟨119, 121, 16, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_28bbba_od4_34 :
    m7a_28bbba_odBoxOk 4
      ⟨121, 125, 16, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_28bbba_od4_35 :
    m7a_28bbba_odBoxOk 4
      ⟨125, 129, 16, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_28bbba_od4_36 :
    m7a_28bbba_odBoxOk 4
      ⟨129, 133, 16, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_28bbba_od4_37 :
    m7a_28bbba_odBoxOk 4
      ⟨133, 137, 16, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_28bbba_od4_38 :
    m7a_28bbba_odBoxOk 4
      ⟨137, 141, 16, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_28bbba_od4_39 :
    m7a_28bbba_odBoxOk 4
      ⟨141, 145, 16, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_28bbba_od4_40 :
    m7a_28bbba_odBoxOk 4
      ⟨145, 149, 16, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_28bbba_od4_41 :
    m7a_28bbba_odBoxOk 4
      ⟨149, 153, 16, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_28bbba_od4_42 :
    m7a_28bbba_odBoxOk 4
      ⟨153, 157, 16, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_28bbba_od4_43 :
    m7a_28bbba_odBoxOk 4
      ⟨157, 161, 16, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_28bbba_od4_44 :
    m7a_28bbba_odBoxOk 4
      ⟨161, 165, 16, 38, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_28bbba_od4_45 :
    m7a_28bbba_odBoxOk 4
      ⟨165, 169, 16, 38, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_28bbba_od4_46 :
    m7a_28bbba_odBoxOk 4
      ⟨169, 173, 16, 38, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_28bbba_od4_47 :
    m7a_28bbba_odBoxOk 4
      ⟨173, 177, 16, 38, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_28bbba_od4_48 :
    m7a_28bbba_odBoxOk 4
      ⟨177, 185, 16, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_28bbba_od4_49 :
    m7a_28bbba_odBoxOk 4
      ⟨185, 193, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_28bbba_od4_50 :
    m7a_28bbba_odBoxOk 4
      ⟨193, 201, 16, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_28bbba_od4_51 :
    m7a_28bbba_odBoxOk 4
      ⟨201, 209, 16, 36, 10, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_28bbba_od4_52 :
    m7a_28bbba_odBoxOk 4
      ⟨209, 217, 16, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_28bbba_od4_53 :
    m7a_28bbba_odBoxOk 4
      ⟨217, 225, 16, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_28bbba_od4_54 :
    m7a_28bbba_odBoxOk 4
      ⟨225, 233, 16, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_28bbba_od4_55 :
    m7a_28bbba_odBoxOk 4
      ⟨233, 241, 16, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_28bbba_od4_56 :
    m7a_28bbba_odBoxOk 4
      ⟨241, 249, 16, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_28bbba_od4_57 :
    m7a_28bbba_odBoxOk 4
      ⟨249, 257, 16, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_28bbba_od4_58 :
    m7a_28bbba_odBoxOk 4
      ⟨257, 265, 16, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_28bbba_od4_59 :
    m7a_28bbba_odBoxOk 4
      ⟨265, 273, 16, 32, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_28bbba_od4_60 :
    m7a_28bbba_odBoxOk 4
      ⟨273, 289, 16, 31, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_28bbba_od4_61 :
    m7a_28bbba_odBoxOk 4
      ⟨289, 305, 16, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_28bbba_od4_62 :
    m7a_28bbba_odBoxOk 4
      ⟨305, 321, 16, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_28bbba_od4_63 :
    m7a_28bbba_odBoxOk 4
      ⟨321, 337, 16, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_28bbba_od4_64 :
    m7a_28bbba_odBoxOk 4
      ⟨337, 353, 16, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_28bbba_od4_65 :
    m7a_28bbba_odBoxOk 4
      ⟨353, 369, 16, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_28bbba_od4_66 :
    m7a_28bbba_odBoxOk 4
      ⟨369, 385, 16, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_28bbba_od4_67 :
    m7a_28bbba_odBoxOk 4
      ⟨385, 401, 16, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_28bbba_od4_68 :
    m7a_28bbba_odBoxOk 4
      ⟨401, 417, 16, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_28bbba_od4_69 :
    m7a_28bbba_odBoxOk 4
      ⟨417, 433, 16, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_28bbba_od4_70 :
    m7a_28bbba_odBoxOk 4
      ⟨433, 449, 16, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_28bbba_od4_71 :
    m7a_28bbba_odBoxOk 4
      ⟨449, 481, 16, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_28bbba_od4_72 :
    m7a_28bbba_odBoxOk 4
      ⟨481, 513, 16, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_28bbba_od4_73 :
    m7a_28bbba_odBoxOk 4
      ⟨513, 545, 16, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_28bbba_od4_74 :
    m7a_28bbba_odBoxOk 4
      ⟨545, 577, 16, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_28bbba_od4_75 :
    m7a_28bbba_odBoxOk 4
      ⟨577, 609, 16, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_28bbba_od4_76 :
    m7a_28bbba_odBoxOk 4
      ⟨609, 641, 16, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_28bbba_od4_77 :
    m7a_28bbba_odBoxOk 4
      ⟨641, 673, 16, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_28bbba_od4_78 :
    m7a_28bbba_odBoxOk 4
      ⟨673, 705, 16, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_28bbba_od4_79 :
    m7a_28bbba_odBoxOk 4
      ⟨1410, 1473, 32, 4, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_28bbba_od4_80 :
    m7a_28bbba_odBoxOk 4
      ⟨1473, 1536, 32, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_28bbba_od4_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7a_28bbba_pPos m7a_28bbba_pNeg m7a_28bbba_pPosCol m7a_28bbba_pNegCol
      4114 4117 10030 10040 8000 4
      48 1
      273 16 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7a_28bbba_pPos m7a_28bbba_pNeg m7a_28bbba_pPosCol m7a_28bbba_pNegCol
      4114 4117 10030 10040 8000 4
      48 1
      5 1 (m7a_28bbba_od4_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_28bbba_od4_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_28bbba_od4_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_28bbba_od4_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_28bbba_od4_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_28bbba_od4_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_28bbba_od4_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_28bbba_od4_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_28bbba_od4_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_28bbba_od4_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_28bbba_od4_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_28bbba_od4_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_28bbba_od4_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_28bbba_od4_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_28bbba_od4_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_28bbba_od4_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_28bbba_od4_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_28bbba_od4_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_28bbba_od4_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_28bbba_od4_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_28bbba_od4_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_28bbba_od4_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_28bbba_od4_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_28bbba_od4_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_28bbba_od4_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_28bbba_od4_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_28bbba_od4_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_28bbba_od4_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_28bbba_od4_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_28bbba_od4_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_28bbba_od4_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_28bbba_od4_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_28bbba_od4_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_28bbba_od4_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_28bbba_od4_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_28bbba_od4_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_28bbba_od4_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_28bbba_od4_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_28bbba_od4_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_28bbba_od4_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_28bbba_od4_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_28bbba_od4_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_28bbba_od4_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_28bbba_od4_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_28bbba_od4_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_28bbba_od4_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_28bbba_od4_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_28bbba_od4_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_28bbba_od4_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_28bbba_od4_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_28bbba_od4_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_28bbba_od4_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_28bbba_od4_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_28bbba_od4_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_28bbba_od4_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_28bbba_od4_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_28bbba_od4_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_28bbba_od4_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_28bbba_od4_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_28bbba_od4_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_28bbba_od4_59 <|
  hr
private theorem m7a_28bbba_od4_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7a_28bbba_pPos m7a_28bbba_pNeg m7a_28bbba_pPosCol m7a_28bbba_pNegCol
      4114 4117 10030 10040 8000 4
      48 1
      273 16 m7a_28bbba_od4_boxes_c1 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_28bbba_od4_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_28bbba_od4_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_28bbba_od4_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_28bbba_od4_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_28bbba_od4_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_28bbba_od4_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_28bbba_od4_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_28bbba_od4_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_28bbba_od4_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_28bbba_od4_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_28bbba_od4_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_28bbba_od4_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_28bbba_od4_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_28bbba_od4_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_28bbba_od4_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_28bbba_od4_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_28bbba_od4_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_28bbba_od4_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_28bbba_od4_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_28bbba_od4_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_28bbba_od4_80 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m7a_28bbba_od4_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7a_28bbba_pPos m7a_28bbba_pNeg m7a_28bbba_pPosCol m7a_28bbba_pNegCol
      4114 4117 10030 10040 8000 4
      48 1
      5 1 m7a_28bbba_od4_boxes = true :=
  m7a_28bbba_od4_ok_s0 <|
  m7a_28bbba_od4_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
