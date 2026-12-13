/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7BbHiB02aCore

/-!
# Mixed Odd Chunk 5 for `[0.512,0.5135]x[1.37625,1.378125]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [5..5]` for `m7bbhb_02a` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m7bbhb_02a_od5_0 :
    m7bbhb_02a_odBoxOk 5
      ⟨96, 97, 16, 42, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od5_1 :
    m7bbhb_02a_odBoxOk 5
      ⟨97, 98, 16, 42, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od5_2 :
    m7bbhb_02a_odBoxOk 5
      ⟨98, 99, 16, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od5_3 :
    m7bbhb_02a_odBoxOk 5
      ⟨99, 100, 16, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od5_4 :
    m7bbhb_02a_odBoxOk 5
      ⟨200, 201, 32, 42, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od5_5 :
    m7bbhb_02a_odBoxOk 5
      ⟨201, 202, 32, 42, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od5_6 :
    m7bbhb_02a_odBoxOk 5
      ⟨202, 203, 32, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od5_7 :
    m7bbhb_02a_odBoxOk 5
      ⟨203, 204, 32, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od5_8 :
    m7bbhb_02a_odBoxOk 5
      ⟨204, 205, 32, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od5_9 :
    m7bbhb_02a_odBoxOk 5
      ⟨205, 206, 32, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od5_10 :
    m7bbhb_02a_odBoxOk 5
      ⟨206, 207, 32, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od5_11 :
    m7bbhb_02a_odBoxOk 5
      ⟨207, 208, 32, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od5_12 :
    m7bbhb_02a_odBoxOk 5
      ⟨208, 209, 32, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od5_13 :
    m7bbhb_02a_odBoxOk 5
      ⟨209, 210, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od5_14 :
    m7bbhb_02a_odBoxOk 5
      ⟨210, 211, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od5_15 :
    m7bbhb_02a_odBoxOk 5
      ⟨211, 212, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od5_16 :
    m7bbhb_02a_odBoxOk 5
      ⟨212, 213, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od5_17 :
    m7bbhb_02a_odBoxOk 5
      ⟨213, 214, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od5_18 :
    m7bbhb_02a_odBoxOk 5
      ⟨214, 215, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od5_19 :
    m7bbhb_02a_odBoxOk 5
      ⟨215, 216, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od5_20 :
    m7bbhb_02a_odBoxOk 5
      ⟨216, 217, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od5_21 :
    m7bbhb_02a_odBoxOk 5
      ⟨217, 218, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od5_22 :
    m7bbhb_02a_odBoxOk 5
      ⟨218, 219, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od5_23 :
    m7bbhb_02a_odBoxOk 5
      ⟨219, 220, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od5_24 :
    m7bbhb_02a_odBoxOk 5
      ⟨220, 221, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od5_25 :
    m7bbhb_02a_odBoxOk 5
      ⟨221, 222, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od5_26 :
    m7bbhb_02a_odBoxOk 5
      ⟨222, 223, 32, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od5_27 :
    m7bbhb_02a_odBoxOk 5
      ⟨223, 224, 32, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od5_28 :
    m7bbhb_02a_odBoxOk 5
      ⟨224, 225, 32, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od5_29 :
    m7bbhb_02a_odBoxOk 5
      ⟨225, 226, 32, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od5_30 :
    m7bbhb_02a_odBoxOk 5
      ⟨226, 227, 32, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od5_31 :
    m7bbhb_02a_odBoxOk 5
      ⟨227, 228, 32, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od5_32 :
    m7bbhb_02a_odBoxOk 5
      ⟨228, 229, 32, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od5_33 :
    m7bbhb_02a_odBoxOk 5
      ⟨229, 230, 32, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od5_34 :
    m7bbhb_02a_odBoxOk 5
      ⟨230, 231, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od5_35 :
    m7bbhb_02a_odBoxOk 5
      ⟨231, 232, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od5_36 :
    m7bbhb_02a_odBoxOk 5
      ⟨232, 233, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od5_37 :
    m7bbhb_02a_odBoxOk 5
      ⟨233, 234, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od5_38 :
    m7bbhb_02a_odBoxOk 5
      ⟨234, 235, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od5_39 :
    m7bbhb_02a_odBoxOk 5
      ⟨235, 236, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od5_40 :
    m7bbhb_02a_odBoxOk 5
      ⟨118, 119, 16, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od5_41 :
    m7bbhb_02a_odBoxOk 5
      ⟨119, 120, 16, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od5_42 :
    m7bbhb_02a_odBoxOk 5
      ⟨120, 121, 16, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od5_43 :
    m7bbhb_02a_odBoxOk 5
      ⟨121, 122, 16, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od5_44 :
    m7bbhb_02a_odBoxOk 5
      ⟨122, 123, 16, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od5_45 :
    m7bbhb_02a_odBoxOk 5
      ⟨123, 124, 16, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od5_46 :
    m7bbhb_02a_odBoxOk 5
      ⟨124, 125, 16, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od5_47 :
    m7bbhb_02a_odBoxOk 5
      ⟨125, 127, 16, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od5_48 :
    m7bbhb_02a_odBoxOk 5
      ⟨127, 129, 16, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od5_49 :
    m7bbhb_02a_odBoxOk 5
      ⟨129, 131, 16, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od5_50 :
    m7bbhb_02a_odBoxOk 5
      ⟨131, 133, 16, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od5_51 :
    m7bbhb_02a_odBoxOk 5
      ⟨133, 135, 16, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od5_52 :
    m7bbhb_02a_odBoxOk 5
      ⟨135, 137, 16, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od5_53 :
    m7bbhb_02a_odBoxOk 5
      ⟨137, 139, 16, 40, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od5_54 :
    m7bbhb_02a_odBoxOk 5
      ⟨139, 141, 16, 40, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od5_55 :
    m7bbhb_02a_odBoxOk 5
      ⟨141, 145, 16, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od5_56 :
    m7bbhb_02a_odBoxOk 5
      ⟨145, 149, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od5_57 :
    m7bbhb_02a_odBoxOk 5
      ⟨149, 153, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od5_58 :
    m7bbhb_02a_odBoxOk 5
      ⟨153, 157, 16, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od5_59 :
    m7bbhb_02a_odBoxOk 5
      ⟨157, 161, 16, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od5_60 :
    m7bbhb_02a_odBoxOk 5
      ⟨161, 165, 16, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od5_61 :
    m7bbhb_02a_odBoxOk 5
      ⟨165, 169, 16, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od5_62 :
    m7bbhb_02a_odBoxOk 5
      ⟨169, 173, 16, 38, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od5_63 :
    m7bbhb_02a_odBoxOk 5
      ⟨173, 177, 16, 38, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od5_64 :
    m7bbhb_02a_odBoxOk 5
      ⟨177, 181, 16, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od5_65 :
    m7bbhb_02a_odBoxOk 5
      ⟨181, 189, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od5_66 :
    m7bbhb_02a_odBoxOk 5
      ⟨189, 197, 16, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od5_67 :
    m7bbhb_02a_odBoxOk 5
      ⟨197, 205, 16, 36, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od5_68 :
    m7bbhb_02a_odBoxOk 5
      ⟨205, 213, 16, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od5_69 :
    m7bbhb_02a_odBoxOk 5
      ⟨213, 221, 16, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od5_70 :
    m7bbhb_02a_odBoxOk 5
      ⟨221, 229, 16, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od5_71 :
    m7bbhb_02a_odBoxOk 5
      ⟨229, 237, 16, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od5_72 :
    m7bbhb_02a_odBoxOk 5
      ⟨237, 245, 16, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od5_73 :
    m7bbhb_02a_odBoxOk 5
      ⟨245, 253, 16, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od5_74 :
    m7bbhb_02a_odBoxOk 5
      ⟨253, 261, 16, 33, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od5_75 :
    m7bbhb_02a_odBoxOk 5
      ⟨261, 269, 16, 32, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od5_76 :
    m7bbhb_02a_odBoxOk 5
      ⟨269, 277, 16, 32, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od5_77 :
    m7bbhb_02a_odBoxOk 5
      ⟨277, 293, 16, 31, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od5_78 :
    m7bbhb_02a_odBoxOk 5
      ⟨293, 309, 16, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od5_79 :
    m7bbhb_02a_odBoxOk 5
      ⟨309, 325, 16, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od5_80 :
    m7bbhb_02a_odBoxOk 5
      ⟨325, 341, 16, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od5_81 :
    m7bbhb_02a_odBoxOk 5
      ⟨341, 357, 16, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od5_82 :
    m7bbhb_02a_odBoxOk 5
      ⟨357, 373, 16, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od5_83 :
    m7bbhb_02a_odBoxOk 5
      ⟨373, 389, 16, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od5_84 :
    m7bbhb_02a_odBoxOk 5
      ⟨389, 405, 16, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od5_85 :
    m7bbhb_02a_odBoxOk 5
      ⟨405, 421, 16, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od5_86 :
    m7bbhb_02a_odBoxOk 5
      ⟨421, 437, 16, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od5_87 :
    m7bbhb_02a_odBoxOk 5
      ⟨437, 453, 16, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od5_88 :
    m7bbhb_02a_odBoxOk 5
      ⟨453, 485, 16, 20, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od5_89 :
    m7bbhb_02a_odBoxOk 5
      ⟨485, 517, 16, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od5_90 :
    m7bbhb_02a_odBoxOk 5
      ⟨517, 549, 16, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od5_91 :
    m7bbhb_02a_odBoxOk 5
      ⟨549, 581, 16, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od5_92 :
    m7bbhb_02a_odBoxOk 5
      ⟨581, 613, 16, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od5_93 :
    m7bbhb_02a_odBoxOk 5
      ⟨613, 645, 16, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od5_94 :
    m7bbhb_02a_odBoxOk 5
      ⟨645, 677, 16, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od5_95 :
    m7bbhb_02a_odBoxOk 5
      ⟨677, 709, 16, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od5_96 :
    m7bbhb_02a_odBoxOk 5
      ⟨1418, 1477, 32, 4, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od5_97 :
    m7bbhb_02a_odBoxOk 5
      ⟨1477, 1536, 32, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od5_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bbhb_02a_pPos m7bbhb_02a_pNeg m7bbhb_02a_pPosCol m7bbhb_02a_pNegCol
      4096 4108 11010 11025 8000 5
      48 1
      161 16 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bbhb_02a_pPos m7bbhb_02a_pNeg m7bbhb_02a_pPosCol m7bbhb_02a_pNegCol
      4096 4108 11010 11025 8000 5
      48 1
      6 1 (m7bbhb_02a_od5_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od5_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od5_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od5_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od5_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od5_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od5_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od5_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od5_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od5_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od5_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od5_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od5_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od5_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od5_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od5_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od5_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od5_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od5_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od5_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od5_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od5_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od5_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od5_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od5_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od5_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od5_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od5_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od5_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od5_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od5_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od5_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od5_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od5_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od5_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od5_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od5_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od5_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od5_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od5_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od5_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od5_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od5_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od5_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od5_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od5_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od5_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od5_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od5_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od5_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od5_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od5_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od5_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od5_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od5_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od5_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od5_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od5_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od5_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od5_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od5_59 <|
  hr
private theorem m7bbhb_02a_od5_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bbhb_02a_pPos m7bbhb_02a_pNeg m7bbhb_02a_pPosCol m7bbhb_02a_pNegCol
      4096 4108 11010 11025 8000 5
      48 1
      161 16 m7bbhb_02a_od5_boxes_c1 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od5_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od5_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od5_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od5_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od5_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od5_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od5_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od5_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od5_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od5_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od5_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od5_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od5_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od5_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od5_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od5_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od5_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od5_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od5_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od5_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od5_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od5_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od5_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od5_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od5_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od5_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od5_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od5_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od5_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od5_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od5_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od5_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od5_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od5_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od5_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od5_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od5_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od5_97 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m7bbhb_02a_od5_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bbhb_02a_pPos m7bbhb_02a_pNeg m7bbhb_02a_pPosCol m7bbhb_02a_pNegCol
      4096 4108 11010 11025 8000 5
      48 1
      6 1 m7bbhb_02a_od5_boxes = true :=
  m7bbhb_02a_od5_ok_s0 <|
  m7bbhb_02a_od5_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
