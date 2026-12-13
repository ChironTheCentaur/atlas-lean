/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7BbLo09bbbCore

/-!
# Mixed Odd Chunk 5 for `[0.51425,0.515]x[1.349063,1.35]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [5..5]` for `m7bblo_09bbb` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m7bblo_09bbb_od5_0 :
    m7bblo_09bbb_odBoxOk 5
      ⟨96, 97, 16, 42, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m7bblo_09bbb_od5_1 :
    m7bblo_09bbb_odBoxOk 5
      ⟨97, 98, 16, 42, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m7bblo_09bbb_od5_2 :
    m7bblo_09bbb_odBoxOk 5
      ⟨98, 99, 16, 42, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m7bblo_09bbb_od5_3 :
    m7bblo_09bbb_odBoxOk 5
      ⟨99, 100, 16, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7bblo_09bbb_od5_4 :
    m7bblo_09bbb_odBoxOk 5
      ⟨200, 201, 32, 42, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m7bblo_09bbb_od5_5 :
    m7bblo_09bbb_odBoxOk 5
      ⟨201, 202, 32, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m7bblo_09bbb_od5_6 :
    m7bblo_09bbb_odBoxOk 5
      ⟨202, 203, 32, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m7bblo_09bbb_od5_7 :
    m7bblo_09bbb_odBoxOk 5
      ⟨203, 204, 32, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m7bblo_09bbb_od5_8 :
    m7bblo_09bbb_odBoxOk 5
      ⟨204, 205, 32, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m7bblo_09bbb_od5_9 :
    m7bblo_09bbb_odBoxOk 5
      ⟨205, 206, 32, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m7bblo_09bbb_od5_10 :
    m7bblo_09bbb_odBoxOk 5
      ⟨206, 207, 32, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m7bblo_09bbb_od5_11 :
    m7bblo_09bbb_odBoxOk 5
      ⟨207, 208, 32, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m7bblo_09bbb_od5_12 :
    m7bblo_09bbb_odBoxOk 5
      ⟨208, 209, 32, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09bbb_od5_13 :
    m7bblo_09bbb_odBoxOk 5
      ⟨209, 210, 32, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09bbb_od5_14 :
    m7bblo_09bbb_odBoxOk 5
      ⟨210, 211, 32, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09bbb_od5_15 :
    m7bblo_09bbb_odBoxOk 5
      ⟨211, 212, 32, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09bbb_od5_16 :
    m7bblo_09bbb_odBoxOk 5
      ⟨212, 213, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09bbb_od5_17 :
    m7bblo_09bbb_odBoxOk 5
      ⟨213, 214, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09bbb_od5_18 :
    m7bblo_09bbb_odBoxOk 5
      ⟨214, 215, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09bbb_od5_19 :
    m7bblo_09bbb_odBoxOk 5
      ⟨215, 216, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09bbb_od5_20 :
    m7bblo_09bbb_odBoxOk 5
      ⟨216, 217, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09bbb_od5_21 :
    m7bblo_09bbb_odBoxOk 5
      ⟨217, 218, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09bbb_od5_22 :
    m7bblo_09bbb_odBoxOk 5
      ⟨218, 219, 32, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09bbb_od5_23 :
    m7bblo_09bbb_odBoxOk 5
      ⟨219, 220, 32, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09bbb_od5_24 :
    m7bblo_09bbb_odBoxOk 5
      ⟨220, 221, 32, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09bbb_od5_25 :
    m7bblo_09bbb_odBoxOk 5
      ⟨221, 222, 32, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09bbb_od5_26 :
    m7bblo_09bbb_odBoxOk 5
      ⟨222, 223, 32, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09bbb_od5_27 :
    m7bblo_09bbb_odBoxOk 5
      ⟨223, 224, 32, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09bbb_od5_28 :
    m7bblo_09bbb_odBoxOk 5
      ⟨224, 225, 32, 41, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09bbb_od5_29 :
    m7bblo_09bbb_odBoxOk 5
      ⟨450, 451, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09bbb_od5_30 :
    m7bblo_09bbb_odBoxOk 5
      ⟨451, 452, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09bbb_od5_31 :
    m7bblo_09bbb_odBoxOk 5
      ⟨226, 227, 32, 41, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09bbb_od5_32 :
    m7bblo_09bbb_odBoxOk 5
      ⟨227, 228, 32, 41, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09bbb_od5_33 :
    m7bblo_09bbb_odBoxOk 5
      ⟨228, 229, 32, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09bbb_od5_34 :
    m7bblo_09bbb_odBoxOk 5
      ⟨229, 230, 32, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09bbb_od5_35 :
    m7bblo_09bbb_odBoxOk 5
      ⟨230, 231, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09bbb_od5_36 :
    m7bblo_09bbb_odBoxOk 5
      ⟨231, 232, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09bbb_od5_37 :
    m7bblo_09bbb_odBoxOk 5
      ⟨232, 233, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09bbb_od5_38 :
    m7bblo_09bbb_odBoxOk 5
      ⟨233, 234, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09bbb_od5_39 :
    m7bblo_09bbb_odBoxOk 5
      ⟨117, 118, 16, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09bbb_od5_40 :
    m7bblo_09bbb_odBoxOk 5
      ⟨118, 119, 16, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09bbb_od5_41 :
    m7bblo_09bbb_odBoxOk 5
      ⟨119, 120, 16, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09bbb_od5_42 :
    m7bblo_09bbb_odBoxOk 5
      ⟨120, 121, 16, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09bbb_od5_43 :
    m7bblo_09bbb_odBoxOk 5
      ⟨121, 122, 16, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09bbb_od5_44 :
    m7bblo_09bbb_odBoxOk 5
      ⟨122, 123, 16, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09bbb_od5_45 :
    m7bblo_09bbb_odBoxOk 5
      ⟨123, 125, 16, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09bbb_od5_46 :
    m7bblo_09bbb_odBoxOk 5
      ⟨125, 127, 16, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09bbb_od5_47 :
    m7bblo_09bbb_odBoxOk 5
      ⟨127, 129, 16, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09bbb_od5_48 :
    m7bblo_09bbb_odBoxOk 5
      ⟨129, 131, 16, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09bbb_od5_49 :
    m7bblo_09bbb_odBoxOk 5
      ⟨131, 133, 16, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09bbb_od5_50 :
    m7bblo_09bbb_odBoxOk 5
      ⟨133, 135, 16, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09bbb_od5_51 :
    m7bblo_09bbb_odBoxOk 5
      ⟨135, 139, 16, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09bbb_od5_52 :
    m7bblo_09bbb_odBoxOk 5
      ⟨139, 143, 16, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09bbb_od5_53 :
    m7bblo_09bbb_odBoxOk 5
      ⟨143, 147, 16, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09bbb_od5_54 :
    m7bblo_09bbb_odBoxOk 5
      ⟨147, 151, 16, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09bbb_od5_55 :
    m7bblo_09bbb_odBoxOk 5
      ⟨151, 155, 16, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09bbb_od5_56 :
    m7bblo_09bbb_odBoxOk 5
      ⟨155, 159, 16, 39, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09bbb_od5_57 :
    m7bblo_09bbb_odBoxOk 5
      ⟨159, 167, 16, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09bbb_od5_58 :
    m7bblo_09bbb_odBoxOk 5
      ⟨167, 175, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09bbb_od5_59 :
    m7bblo_09bbb_odBoxOk 5
      ⟨175, 183, 16, 38, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09bbb_od5_60 :
    m7bblo_09bbb_odBoxOk 5
      ⟨183, 191, 16, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09bbb_od5_61 :
    m7bblo_09bbb_odBoxOk 5
      ⟨191, 199, 16, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09bbb_od5_62 :
    m7bblo_09bbb_odBoxOk 5
      ⟨199, 207, 16, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09bbb_od5_63 :
    m7bblo_09bbb_odBoxOk 5
      ⟨207, 215, 16, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09bbb_od5_64 :
    m7bblo_09bbb_odBoxOk 5
      ⟨215, 231, 16, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09bbb_od5_65 :
    m7bblo_09bbb_odBoxOk 5
      ⟨231, 247, 16, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09bbb_od5_66 :
    m7bblo_09bbb_odBoxOk 5
      ⟨247, 263, 16, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09bbb_od5_67 :
    m7bblo_09bbb_odBoxOk 5
      ⟨263, 279, 16, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09bbb_od5_68 :
    m7bblo_09bbb_odBoxOk 5
      ⟨279, 295, 16, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09bbb_od5_69 :
    m7bblo_09bbb_odBoxOk 5
      ⟨295, 311, 16, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09bbb_od5_70 :
    m7bblo_09bbb_odBoxOk 5
      ⟨311, 327, 16, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09bbb_od5_71 :
    m7bblo_09bbb_odBoxOk 5
      ⟨327, 343, 16, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09bbb_od5_72 :
    m7bblo_09bbb_odBoxOk 5
      ⟨343, 375, 16, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09bbb_od5_73 :
    m7bblo_09bbb_odBoxOk 5
      ⟨375, 407, 16, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09bbb_od5_74 :
    m7bblo_09bbb_odBoxOk 5
      ⟨407, 439, 16, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09bbb_od5_75 :
    m7bblo_09bbb_odBoxOk 5
      ⟨439, 471, 16, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09bbb_od5_76 :
    m7bblo_09bbb_odBoxOk 5
      ⟨471, 503, 16, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09bbb_od5_77 :
    m7bblo_09bbb_odBoxOk 5
      ⟨503, 535, 16, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09bbb_od5_78 :
    m7bblo_09bbb_odBoxOk 5
      ⟨535, 567, 16, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09bbb_od5_79 :
    m7bblo_09bbb_odBoxOk 5
      ⟨567, 631, 16, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09bbb_od5_80 :
    m7bblo_09bbb_odBoxOk 5
      ⟨631, 695, 16, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09bbb_od5_81 :
    m7bblo_09bbb_odBoxOk 5
      ⟨695, 759, 16, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09bbb_od5_82 :
    m7bblo_09bbb_odBoxOk 5
      ⟨759, 768, 16, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09bbb_od5_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bblo_09bbb_pPos m7bblo_09bbb_pNeg m7bblo_09bbb_pPosCol m7bblo_09bbb_pNegCol
      8228 8240 21585 21600 16000 5
      48 1
      183 16 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bblo_09bbb_pPos m7bblo_09bbb_pNeg m7bblo_09bbb_pPosCol m7bblo_09bbb_pNegCol
      8228 8240 21585 21600 16000 5
      48 1
      6 1 (m7bblo_09bbb_od5_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09bbb_od5_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09bbb_od5_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09bbb_od5_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09bbb_od5_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09bbb_od5_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09bbb_od5_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09bbb_od5_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09bbb_od5_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09bbb_od5_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09bbb_od5_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09bbb_od5_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09bbb_od5_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09bbb_od5_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09bbb_od5_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09bbb_od5_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09bbb_od5_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09bbb_od5_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09bbb_od5_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09bbb_od5_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09bbb_od5_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09bbb_od5_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09bbb_od5_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09bbb_od5_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09bbb_od5_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09bbb_od5_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09bbb_od5_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09bbb_od5_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09bbb_od5_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09bbb_od5_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09bbb_od5_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09bbb_od5_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09bbb_od5_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09bbb_od5_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09bbb_od5_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09bbb_od5_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09bbb_od5_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09bbb_od5_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09bbb_od5_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09bbb_od5_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09bbb_od5_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09bbb_od5_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09bbb_od5_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09bbb_od5_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09bbb_od5_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09bbb_od5_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09bbb_od5_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09bbb_od5_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09bbb_od5_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09bbb_od5_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09bbb_od5_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09bbb_od5_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09bbb_od5_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09bbb_od5_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09bbb_od5_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09bbb_od5_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09bbb_od5_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09bbb_od5_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09bbb_od5_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09bbb_od5_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09bbb_od5_59 <|
  hr
private theorem m7bblo_09bbb_od5_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bblo_09bbb_pPos m7bblo_09bbb_pNeg m7bblo_09bbb_pPosCol m7bblo_09bbb_pNegCol
      8228 8240 21585 21600 16000 5
      48 1
      183 16 m7bblo_09bbb_od5_boxes_c1 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09bbb_od5_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09bbb_od5_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09bbb_od5_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09bbb_od5_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09bbb_od5_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09bbb_od5_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09bbb_od5_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09bbb_od5_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09bbb_od5_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09bbb_od5_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09bbb_od5_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09bbb_od5_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09bbb_od5_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09bbb_od5_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09bbb_od5_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09bbb_od5_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09bbb_od5_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09bbb_od5_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09bbb_od5_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09bbb_od5_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09bbb_od5_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09bbb_od5_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09bbb_od5_82 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m7bblo_09bbb_od5_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bblo_09bbb_pPos m7bblo_09bbb_pNeg m7bblo_09bbb_pPosCol m7bblo_09bbb_pNegCol
      8228 8240 21585 21600 16000 5
      48 1
      6 1 m7bblo_09bbb_od5_boxes = true :=
  m7bblo_09bbb_od5_ok_s0 <|
  m7bblo_09bbb_od5_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
