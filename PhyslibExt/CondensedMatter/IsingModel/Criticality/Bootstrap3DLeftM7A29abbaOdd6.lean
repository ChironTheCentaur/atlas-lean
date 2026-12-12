/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7A29abbaCore

/-!
# Mixed Odd Chunk 6 for `[0.51425,0.514625]x[1.25625,1.2575]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [6..6]` for `m7a_29abba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m7a_29abba_od6_0 :
    m7a_29abba_odBoxOk 6
      ⟨112, 113, 16, 41, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_29abba_od6_1 :
    m7a_29abba_odBoxOk 6
      ⟨113, 114, 16, 41, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_29abba_od6_2 :
    m7a_29abba_odBoxOk 6
      ⟨114, 115, 16, 41, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_29abba_od6_3 :
    m7a_29abba_odBoxOk 6
      ⟨230, 231, 32, 41, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_29abba_od6_4 :
    m7a_29abba_odBoxOk 6
      ⟨231, 232, 32, 41, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_29abba_od6_5 :
    m7a_29abba_odBoxOk 6
      ⟨232, 233, 32, 41, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_29abba_od6_6 :
    m7a_29abba_odBoxOk 6
      ⟨233, 234, 32, 41, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_29abba_od6_7 :
    m7a_29abba_odBoxOk 6
      ⟨234, 235, 32, 41, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_29abba_od6_8 :
    m7a_29abba_odBoxOk 6
      ⟨235, 236, 32, 41, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_29abba_od6_9 :
    m7a_29abba_odBoxOk 6
      ⟨236, 237, 32, 41, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_29abba_od6_10 :
    m7a_29abba_odBoxOk 6
      ⟨237, 238, 32, 41, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_29abba_od6_11 :
    m7a_29abba_odBoxOk 6
      ⟨238, 239, 32, 41, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_29abba_od6_12 :
    m7a_29abba_odBoxOk 6
      ⟨239, 240, 32, 41, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_29abba_od6_13 :
    m7a_29abba_odBoxOk 6
      ⟨240, 241, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29abba_od6_14 :
    m7a_29abba_odBoxOk 6
      ⟨241, 242, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29abba_od6_15 :
    m7a_29abba_odBoxOk 6
      ⟨242, 243, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29abba_od6_16 :
    m7a_29abba_odBoxOk 6
      ⟨243, 244, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29abba_od6_17 :
    m7a_29abba_odBoxOk 6
      ⟨244, 245, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29abba_od6_18 :
    m7a_29abba_odBoxOk 6
      ⟨245, 246, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29abba_od6_19 :
    m7a_29abba_odBoxOk 6
      ⟨123, 124, 16, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29abba_od6_20 :
    m7a_29abba_odBoxOk 6
      ⟨124, 125, 16, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29abba_od6_21 :
    m7a_29abba_odBoxOk 6
      ⟨125, 126, 16, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29abba_od6_22 :
    m7a_29abba_odBoxOk 6
      ⟨126, 127, 16, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29abba_od6_23 :
    m7a_29abba_odBoxOk 6
      ⟨127, 128, 16, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29abba_od6_24 :
    m7a_29abba_odBoxOk 6
      ⟨128, 129, 16, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29abba_od6_25 :
    m7a_29abba_odBoxOk 6
      ⟨129, 130, 16, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29abba_od6_26 :
    m7a_29abba_odBoxOk 6
      ⟨130, 131, 16, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29abba_od6_27 :
    m7a_29abba_odBoxOk 6
      ⟨131, 133, 16, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29abba_od6_28 :
    m7a_29abba_odBoxOk 6
      ⟨133, 135, 16, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29abba_od6_29 :
    m7a_29abba_odBoxOk 6
      ⟨135, 137, 16, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29abba_od6_30 :
    m7a_29abba_odBoxOk 6
      ⟨137, 139, 16, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29abba_od6_31 :
    m7a_29abba_odBoxOk 6
      ⟨139, 141, 16, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29abba_od6_32 :
    m7a_29abba_odBoxOk 6
      ⟨141, 143, 16, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29abba_od6_33 :
    m7a_29abba_odBoxOk 6
      ⟨143, 145, 16, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29abba_od6_34 :
    m7a_29abba_odBoxOk 6
      ⟨145, 147, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29abba_od6_35 :
    m7a_29abba_odBoxOk 6
      ⟨147, 149, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29abba_od6_36 :
    m7a_29abba_odBoxOk 6
      ⟨149, 151, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29abba_od6_37 :
    m7a_29abba_odBoxOk 6
      ⟨151, 153, 16, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29abba_od6_38 :
    m7a_29abba_odBoxOk 6
      ⟨153, 157, 16, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29abba_od6_39 :
    m7a_29abba_odBoxOk 6
      ⟨157, 161, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29abba_od6_40 :
    m7a_29abba_odBoxOk 6
      ⟨161, 165, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29abba_od6_41 :
    m7a_29abba_odBoxOk 6
      ⟨165, 169, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29abba_od6_42 :
    m7a_29abba_odBoxOk 6
      ⟨169, 173, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29abba_od6_43 :
    m7a_29abba_odBoxOk 6
      ⟨173, 177, 16, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29abba_od6_44 :
    m7a_29abba_odBoxOk 6
      ⟨177, 181, 16, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29abba_od6_45 :
    m7a_29abba_odBoxOk 6
      ⟨181, 185, 16, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29abba_od6_46 :
    m7a_29abba_odBoxOk 6
      ⟨185, 189, 16, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29abba_od6_47 :
    m7a_29abba_odBoxOk 6
      ⟨189, 193, 16, 37, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29abba_od6_48 :
    m7a_29abba_odBoxOk 6
      ⟨193, 197, 16, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29abba_od6_49 :
    m7a_29abba_odBoxOk 6
      ⟨197, 201, 16, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29abba_od6_50 :
    m7a_29abba_odBoxOk 6
      ⟨201, 205, 16, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29abba_od6_51 :
    m7a_29abba_odBoxOk 6
      ⟨205, 213, 16, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29abba_od6_52 :
    m7a_29abba_odBoxOk 6
      ⟨213, 221, 16, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29abba_od6_53 :
    m7a_29abba_odBoxOk 6
      ⟨221, 229, 16, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29abba_od6_54 :
    m7a_29abba_odBoxOk 6
      ⟨229, 237, 16, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_29abba_od6_55 :
    m7a_29abba_odBoxOk 6
      ⟨237, 245, 16, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_29abba_od6_56 :
    m7a_29abba_odBoxOk 6
      ⟨245, 253, 16, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_29abba_od6_57 :
    m7a_29abba_odBoxOk 6
      ⟨253, 261, 16, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_29abba_od6_58 :
    m7a_29abba_odBoxOk 6
      ⟨261, 269, 16, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_29abba_od6_59 :
    m7a_29abba_odBoxOk 6
      ⟨269, 277, 16, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_29abba_od6_60 :
    m7a_29abba_odBoxOk 6
      ⟨277, 285, 16, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_29abba_od6_61 :
    m7a_29abba_odBoxOk 6
      ⟨285, 293, 16, 31, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_29abba_od6_62 :
    m7a_29abba_odBoxOk 6
      ⟨293, 309, 16, 30, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29abba_od6_63 :
    m7a_29abba_odBoxOk 6
      ⟨309, 325, 16, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_29abba_od6_64 :
    m7a_29abba_odBoxOk 6
      ⟨325, 341, 16, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_29abba_od6_65 :
    m7a_29abba_odBoxOk 6
      ⟨341, 357, 16, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_29abba_od6_66 :
    m7a_29abba_odBoxOk 6
      ⟨357, 373, 16, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_29abba_od6_67 :
    m7a_29abba_odBoxOk 6
      ⟨373, 389, 16, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_29abba_od6_68 :
    m7a_29abba_odBoxOk 6
      ⟨389, 405, 16, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_29abba_od6_69 :
    m7a_29abba_odBoxOk 6
      ⟨405, 421, 16, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_29abba_od6_70 :
    m7a_29abba_odBoxOk 6
      ⟨421, 437, 16, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_29abba_od6_71 :
    m7a_29abba_odBoxOk 6
      ⟨437, 453, 16, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_29abba_od6_72 :
    m7a_29abba_odBoxOk 6
      ⟨453, 485, 16, 20, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_29abba_od6_73 :
    m7a_29abba_odBoxOk 6
      ⟨485, 517, 16, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_29abba_od6_74 :
    m7a_29abba_odBoxOk 6
      ⟨517, 549, 16, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_29abba_od6_75 :
    m7a_29abba_odBoxOk 6
      ⟨549, 581, 16, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_29abba_od6_76 :
    m7a_29abba_odBoxOk 6
      ⟨581, 613, 16, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_29abba_od6_77 :
    m7a_29abba_odBoxOk 6
      ⟨613, 645, 16, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_29abba_od6_78 :
    m7a_29abba_odBoxOk 6
      ⟨645, 677, 16, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_29abba_od6_79 :
    m7a_29abba_odBoxOk 6
      ⟨677, 709, 16, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_29abba_od6_80 :
    m7a_29abba_odBoxOk 6
      ⟨1418, 1477, 32, 4, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_29abba_od6_81 :
    m7a_29abba_odBoxOk 6
      ⟨1477, 1536, 32, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_29abba_od6_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7a_29abba_pPos m7a_29abba_pNeg m7a_29abba_pPosCol m7a_29abba_pNegCol
      4114 4117 10050 10060 8000 6
      48 1
      277 16 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7a_29abba_pPos m7a_29abba_pNeg m7a_29abba_pPosCol m7a_29abba_pNegCol
      4114 4117 10050 10060 8000 6
      48 1
      7 1 (m7a_29abba_od6_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abba_od6_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abba_od6_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abba_od6_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abba_od6_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abba_od6_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abba_od6_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abba_od6_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abba_od6_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abba_od6_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abba_od6_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abba_od6_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abba_od6_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abba_od6_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abba_od6_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abba_od6_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abba_od6_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abba_od6_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abba_od6_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abba_od6_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abba_od6_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abba_od6_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abba_od6_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abba_od6_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abba_od6_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abba_od6_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abba_od6_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abba_od6_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abba_od6_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abba_od6_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abba_od6_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abba_od6_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abba_od6_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abba_od6_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abba_od6_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abba_od6_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abba_od6_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abba_od6_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abba_od6_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abba_od6_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abba_od6_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abba_od6_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abba_od6_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abba_od6_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abba_od6_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abba_od6_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abba_od6_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abba_od6_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abba_od6_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abba_od6_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abba_od6_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abba_od6_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abba_od6_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abba_od6_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abba_od6_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abba_od6_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abba_od6_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abba_od6_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abba_od6_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abba_od6_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abba_od6_59 <|
  hr
private theorem m7a_29abba_od6_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7a_29abba_pPos m7a_29abba_pNeg m7a_29abba_pPosCol m7a_29abba_pNegCol
      4114 4117 10050 10060 8000 6
      48 1
      277 16 m7a_29abba_od6_boxes_c1 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abba_od6_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abba_od6_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abba_od6_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abba_od6_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abba_od6_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abba_od6_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abba_od6_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abba_od6_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abba_od6_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abba_od6_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abba_od6_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abba_od6_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abba_od6_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abba_od6_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abba_od6_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abba_od6_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abba_od6_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abba_od6_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abba_od6_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abba_od6_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abba_od6_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abba_od6_81 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m7a_29abba_od6_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7a_29abba_pPos m7a_29abba_pNeg m7a_29abba_pPosCol m7a_29abba_pNegCol
      4114 4117 10050 10060 8000 6
      48 1
      7 1 m7a_29abba_od6_boxes = true :=
  m7a_29abba_od6_ok_s0 <|
  m7a_29abba_od6_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
