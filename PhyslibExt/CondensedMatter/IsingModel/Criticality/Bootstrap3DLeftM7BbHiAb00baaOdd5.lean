/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7BbHiAb00baaCore

/-!
# Mixed Odd Chunk 5 for `[0.512,0.51275]x[1.366875,1.367813]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [5..5]` for `m7bbhab_00baa` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m7bbhab_00baa_od5_0 :
    m7bbhab_00baa_odBoxOk 5
      ⟨96, 97, 16, 42, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbhab_00baa_od5_1 :
    m7bbhab_00baa_odBoxOk 5
      ⟨97, 98, 16, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbhab_00baa_od5_2 :
    m7bbhab_00baa_odBoxOk 5
      ⟨98, 99, 16, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbhab_00baa_od5_3 :
    m7bbhab_00baa_odBoxOk 5
      ⟨198, 199, 32, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbhab_00baa_od5_4 :
    m7bbhab_00baa_odBoxOk 5
      ⟨199, 200, 32, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbhab_00baa_od5_5 :
    m7bbhab_00baa_odBoxOk 5
      ⟨200, 201, 32, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbhab_00baa_od5_6 :
    m7bbhab_00baa_odBoxOk 5
      ⟨201, 202, 32, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbhab_00baa_od5_7 :
    m7bbhab_00baa_odBoxOk 5
      ⟨202, 203, 32, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbhab_00baa_od5_8 :
    m7bbhab_00baa_odBoxOk 5
      ⟨203, 204, 32, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbhab_00baa_od5_9 :
    m7bbhab_00baa_odBoxOk 5
      ⟨204, 205, 32, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbhab_00baa_od5_10 :
    m7bbhab_00baa_odBoxOk 5
      ⟨205, 206, 32, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbhab_00baa_od5_11 :
    m7bbhab_00baa_odBoxOk 5
      ⟨206, 207, 32, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbhab_00baa_od5_12 :
    m7bbhab_00baa_odBoxOk 5
      ⟨207, 208, 32, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbhab_00baa_od5_13 :
    m7bbhab_00baa_odBoxOk 5
      ⟨208, 209, 32, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00baa_od5_14 :
    m7bbhab_00baa_odBoxOk 5
      ⟨209, 210, 32, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00baa_od5_15 :
    m7bbhab_00baa_odBoxOk 5
      ⟨210, 211, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00baa_od5_16 :
    m7bbhab_00baa_odBoxOk 5
      ⟨211, 212, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00baa_od5_17 :
    m7bbhab_00baa_odBoxOk 5
      ⟨212, 213, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00baa_od5_18 :
    m7bbhab_00baa_odBoxOk 5
      ⟨213, 214, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00baa_od5_19 :
    m7bbhab_00baa_odBoxOk 5
      ⟨214, 215, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00baa_od5_20 :
    m7bbhab_00baa_odBoxOk 5
      ⟨215, 216, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00baa_od5_21 :
    m7bbhab_00baa_odBoxOk 5
      ⟨216, 217, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00baa_od5_22 :
    m7bbhab_00baa_odBoxOk 5
      ⟨217, 218, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00baa_od5_23 :
    m7bbhab_00baa_odBoxOk 5
      ⟨218, 219, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00baa_od5_24 :
    m7bbhab_00baa_odBoxOk 5
      ⟨219, 220, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00baa_od5_25 :
    m7bbhab_00baa_odBoxOk 5
      ⟨220, 221, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00baa_od5_26 :
    m7bbhab_00baa_odBoxOk 5
      ⟨221, 222, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00baa_od5_27 :
    m7bbhab_00baa_odBoxOk 5
      ⟨222, 223, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00baa_od5_28 :
    m7bbhab_00baa_odBoxOk 5
      ⟨223, 224, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00baa_od5_29 :
    m7bbhab_00baa_odBoxOk 5
      ⟨224, 225, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00baa_od5_30 :
    m7bbhab_00baa_odBoxOk 5
      ⟨225, 226, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00baa_od5_31 :
    m7bbhab_00baa_odBoxOk 5
      ⟨226, 227, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00baa_od5_32 :
    m7bbhab_00baa_odBoxOk 5
      ⟨227, 228, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00baa_od5_33 :
    m7bbhab_00baa_odBoxOk 5
      ⟨228, 229, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00baa_od5_34 :
    m7bbhab_00baa_odBoxOk 5
      ⟨229, 230, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00baa_od5_35 :
    m7bbhab_00baa_odBoxOk 5
      ⟨230, 231, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00baa_od5_36 :
    m7bbhab_00baa_odBoxOk 5
      ⟨231, 233, 32, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00baa_od5_37 :
    m7bbhab_00baa_odBoxOk 5
      ⟨233, 235, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00baa_od5_38 :
    m7bbhab_00baa_odBoxOk 5
      ⟨235, 237, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00baa_od5_39 :
    m7bbhab_00baa_odBoxOk 5
      ⟨237, 239, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00baa_od5_40 :
    m7bbhab_00baa_odBoxOk 5
      ⟨239, 241, 32, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00baa_od5_41 :
    m7bbhab_00baa_odBoxOk 5
      ⟨241, 243, 32, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00baa_od5_42 :
    m7bbhab_00baa_odBoxOk 5
      ⟨243, 245, 32, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00baa_od5_43 :
    m7bbhab_00baa_odBoxOk 5
      ⟨245, 249, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00baa_od5_44 :
    m7bbhab_00baa_odBoxOk 5
      ⟨249, 253, 32, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00baa_od5_45 :
    m7bbhab_00baa_odBoxOk 5
      ⟨253, 257, 32, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00baa_od5_46 :
    m7bbhab_00baa_odBoxOk 5
      ⟨257, 261, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00baa_od5_47 :
    m7bbhab_00baa_odBoxOk 5
      ⟨261, 265, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00baa_od5_48 :
    m7bbhab_00baa_odBoxOk 5
      ⟨265, 269, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00baa_od5_49 :
    m7bbhab_00baa_odBoxOk 5
      ⟨269, 273, 32, 40, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00baa_od5_50 :
    m7bbhab_00baa_odBoxOk 5
      ⟨273, 281, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00baa_od5_51 :
    m7bbhab_00baa_odBoxOk 5
      ⟨281, 289, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00baa_od5_52 :
    m7bbhab_00baa_odBoxOk 5
      ⟨289, 297, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00baa_od5_53 :
    m7bbhab_00baa_odBoxOk 5
      ⟨297, 305, 32, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00baa_od5_54 :
    m7bbhab_00baa_odBoxOk 5
      ⟨305, 313, 32, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00baa_od5_55 :
    m7bbhab_00baa_odBoxOk 5
      ⟨313, 321, 32, 39, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00baa_od5_56 :
    m7bbhab_00baa_odBoxOk 5
      ⟨321, 329, 32, 38, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00baa_od5_57 :
    m7bbhab_00baa_odBoxOk 5
      ⟨329, 337, 32, 38, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00baa_od5_58 :
    m7bbhab_00baa_odBoxOk 5
      ⟨337, 353, 32, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00baa_od5_59 :
    m7bbhab_00baa_odBoxOk 5
      ⟨353, 369, 32, 37, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00baa_od5_60 :
    m7bbhab_00baa_odBoxOk 5
      ⟨369, 385, 32, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00baa_od5_61 :
    m7bbhab_00baa_odBoxOk 5
      ⟨385, 401, 32, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00baa_od5_62 :
    m7bbhab_00baa_odBoxOk 5
      ⟨401, 417, 32, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00baa_od5_63 :
    m7bbhab_00baa_odBoxOk 5
      ⟨417, 433, 32, 35, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00baa_od5_64 :
    m7bbhab_00baa_odBoxOk 5
      ⟨433, 449, 32, 35, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00baa_od5_65 :
    m7bbhab_00baa_odBoxOk 5
      ⟨449, 465, 32, 34, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00baa_od5_66 :
    m7bbhab_00baa_odBoxOk 5
      ⟨465, 481, 32, 34, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00baa_od5_67 :
    m7bbhab_00baa_odBoxOk 5
      ⟨481, 497, 32, 33, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00baa_od5_68 :
    m7bbhab_00baa_odBoxOk 5
      ⟨497, 529, 32, 33, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00baa_od5_69 :
    m7bbhab_00baa_odBoxOk 5
      ⟨529, 561, 32, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00baa_od5_70 :
    m7bbhab_00baa_odBoxOk 5
      ⟨561, 593, 32, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00baa_od5_71 :
    m7bbhab_00baa_odBoxOk 5
      ⟨593, 625, 32, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00baa_od5_72 :
    m7bbhab_00baa_odBoxOk 5
      ⟨625, 657, 32, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00baa_od5_73 :
    m7bbhab_00baa_odBoxOk 5
      ⟨657, 689, 32, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00baa_od5_74 :
    m7bbhab_00baa_odBoxOk 5
      ⟨689, 721, 32, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00baa_od5_75 :
    m7bbhab_00baa_odBoxOk 5
      ⟨721, 753, 32, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00baa_od5_76 :
    m7bbhab_00baa_odBoxOk 5
      ⟨753, 785, 32, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00baa_od5_77 :
    m7bbhab_00baa_odBoxOk 5
      ⟨785, 817, 32, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00baa_od5_78 :
    m7bbhab_00baa_odBoxOk 5
      ⟨817, 881, 32, 23, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00baa_od5_79 :
    m7bbhab_00baa_odBoxOk 5
      ⟨881, 945, 32, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00baa_od5_80 :
    m7bbhab_00baa_odBoxOk 5
      ⟨945, 1009, 32, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00baa_od5_81 :
    m7bbhab_00baa_odBoxOk 5
      ⟨1009, 1073, 32, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00baa_od5_82 :
    m7bbhab_00baa_odBoxOk 5
      ⟨1073, 1137, 32, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00baa_od5_83 :
    m7bbhab_00baa_odBoxOk 5
      ⟨1137, 1201, 32, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00baa_od5_84 :
    m7bbhab_00baa_odBoxOk 5
      ⟨1201, 1265, 32, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00baa_od5_85 :
    m7bbhab_00baa_odBoxOk 5
      ⟨1265, 1329, 32, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00baa_od5_86 :
    m7bbhab_00baa_odBoxOk 5
      ⟨1329, 1393, 32, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00baa_od5_87 :
    m7bbhab_00baa_odBoxOk 5
      ⟨1393, 1457, 32, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00baa_od5_88 :
    m7bbhab_00baa_odBoxOk 5
      ⟨1457, 1536, 32, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00baa_od5_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bbhab_00baa_pPos m7bbhab_00baa_pNeg m7bbhab_00baa_pPosCol m7bbhab_00baa_pNegCol
      8192 8204 21870 21885 16000 5
      48 1
      369 32 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bbhab_00baa_pPos m7bbhab_00baa_pNeg m7bbhab_00baa_pPosCol m7bbhab_00baa_pNegCol
      8192 8204 21870 21885 16000 5
      48 1
      6 1 (m7bbhab_00baa_od5_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00baa_od5_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00baa_od5_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00baa_od5_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00baa_od5_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00baa_od5_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00baa_od5_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00baa_od5_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00baa_od5_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00baa_od5_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00baa_od5_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00baa_od5_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00baa_od5_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00baa_od5_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00baa_od5_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00baa_od5_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00baa_od5_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00baa_od5_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00baa_od5_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00baa_od5_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00baa_od5_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00baa_od5_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00baa_od5_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00baa_od5_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00baa_od5_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00baa_od5_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00baa_od5_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00baa_od5_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00baa_od5_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00baa_od5_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00baa_od5_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00baa_od5_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00baa_od5_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00baa_od5_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00baa_od5_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00baa_od5_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00baa_od5_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00baa_od5_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00baa_od5_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00baa_od5_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00baa_od5_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00baa_od5_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00baa_od5_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00baa_od5_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00baa_od5_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00baa_od5_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00baa_od5_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00baa_od5_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00baa_od5_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00baa_od5_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00baa_od5_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00baa_od5_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00baa_od5_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00baa_od5_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00baa_od5_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00baa_od5_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00baa_od5_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00baa_od5_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00baa_od5_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00baa_od5_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00baa_od5_59 <|
  hr
private theorem m7bbhab_00baa_od5_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bbhab_00baa_pPos m7bbhab_00baa_pNeg m7bbhab_00baa_pPosCol m7bbhab_00baa_pNegCol
      8192 8204 21870 21885 16000 5
      48 1
      369 32 m7bbhab_00baa_od5_boxes_c1 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00baa_od5_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00baa_od5_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00baa_od5_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00baa_od5_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00baa_od5_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00baa_od5_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00baa_od5_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00baa_od5_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00baa_od5_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00baa_od5_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00baa_od5_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00baa_od5_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00baa_od5_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00baa_od5_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00baa_od5_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00baa_od5_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00baa_od5_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00baa_od5_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00baa_od5_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00baa_od5_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00baa_od5_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00baa_od5_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00baa_od5_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00baa_od5_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00baa_od5_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00baa_od5_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00baa_od5_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00baa_od5_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00baa_od5_88 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m7bbhab_00baa_od5_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bbhab_00baa_pPos m7bbhab_00baa_pNeg m7bbhab_00baa_pPosCol m7bbhab_00baa_pNegCol
      8192 8204 21870 21885 16000 5
      48 1
      6 1 m7bbhab_00baa_od5_boxes = true :=
  m7bbhab_00baa_od5_ok_s0 <|
  m7bbhab_00baa_od5_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
