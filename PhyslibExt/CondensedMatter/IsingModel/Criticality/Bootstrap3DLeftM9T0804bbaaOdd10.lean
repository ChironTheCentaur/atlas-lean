/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T0804bbaaCore

/-!
# Mixed Odd Chunk 10 for `[0.51675,0.516875]x[1.398,1.39825]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [10..11]` for `m9t08_04bbaa` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9t08_04bbaa_od10_0 :
    m9t08_04bbaa_odBoxOk 10
      ⟨88, 89, 8, 49, 7, 1, true⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od10_1 :
    m9t08_04bbaa_odBoxOk 10
      ⟨89, 90, 8, 49, 7, 1, true⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od10_2 :
    m9t08_04bbaa_odBoxOk 10
      ⟨90, 91, 8, 49, 7, 1, true⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od10_3 :
    m9t08_04bbaa_odBoxOk 10
      ⟨91, 92, 8, 49, 7, 1, true⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od10_4 :
    m9t08_04bbaa_odBoxOk 10
      ⟨92, 93, 8, 49, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od10_5 :
    m9t08_04bbaa_odBoxOk 10
      ⟨93, 94, 8, 49, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od10_6 :
    m9t08_04bbaa_odBoxOk 10
      ⟨94, 95, 8, 49, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od10_7 :
    m9t08_04bbaa_odBoxOk 10
      ⟨95, 96, 8, 49, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od10_8 :
    m9t08_04bbaa_odBoxOk 10
      ⟨96, 97, 8, 48, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od10_9 :
    m9t08_04bbaa_odBoxOk 10
      ⟨97, 98, 8, 48, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od10_10 :
    m9t08_04bbaa_odBoxOk 10
      ⟨98, 99, 8, 48, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od10_11 :
    m9t08_04bbaa_odBoxOk 10
      ⟨99, 100, 8, 48, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od10_12 :
    m9t08_04bbaa_odBoxOk 10
      ⟨100, 101, 8, 48, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od10_13 :
    m9t08_04bbaa_odBoxOk 10
      ⟨101, 102, 8, 48, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od10_14 :
    m9t08_04bbaa_odBoxOk 10
      ⟨102, 103, 8, 48, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od10_15 :
    m9t08_04bbaa_odBoxOk 10
      ⟨103, 104, 8, 48, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od10_16 :
    m9t08_04bbaa_odBoxOk 10
      ⟨104, 105, 8, 47, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od10_17 :
    m9t08_04bbaa_odBoxOk 10
      ⟨105, 106, 8, 47, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od10_18 :
    m9t08_04bbaa_odBoxOk 10
      ⟨106, 107, 8, 47, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od10_19 :
    m9t08_04bbaa_odBoxOk 10
      ⟨107, 108, 8, 47, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od10_20 :
    m9t08_04bbaa_odBoxOk 10
      ⟨108, 109, 8, 47, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od10_21 :
    m9t08_04bbaa_odBoxOk 10
      ⟨109, 110, 8, 47, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od10_22 :
    m9t08_04bbaa_odBoxOk 10
      ⟨110, 111, 8, 47, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od10_23 :
    m9t08_04bbaa_odBoxOk 10
      ⟨111, 112, 8, 47, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od10_24 :
    m9t08_04bbaa_odBoxOk 10
      ⟨112, 113, 8, 46, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od10_25 :
    m9t08_04bbaa_odBoxOk 10
      ⟨113, 114, 8, 46, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od10_26 :
    m9t08_04bbaa_odBoxOk 10
      ⟨114, 115, 8, 46, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od10_27 :
    m9t08_04bbaa_odBoxOk 10
      ⟨115, 116, 8, 46, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od10_28 :
    m9t08_04bbaa_odBoxOk 10
      ⟨116, 117, 8, 46, 9, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od10_29 :
    m9t08_04bbaa_odBoxOk 10
      ⟨117, 119, 8, 46, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od10_30 :
    m9t08_04bbaa_odBoxOk 10
      ⟨119, 121, 8, 46, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od10_31 :
    m9t08_04bbaa_odBoxOk 10
      ⟨121, 123, 8, 45, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od10_32 :
    m9t08_04bbaa_odBoxOk 10
      ⟨123, 125, 8, 45, 9, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od10_33 :
    m9t08_04bbaa_odBoxOk 10
      ⟨125, 127, 8, 45, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od10_34 :
    m9t08_04bbaa_odBoxOk 10
      ⟨127, 129, 8, 45, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od10_35 :
    m9t08_04bbaa_odBoxOk 10
      ⟨129, 131, 8, 44, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od10_36 :
    m9t08_04bbaa_odBoxOk 10
      ⟨131, 133, 8, 44, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od10_37 :
    m9t08_04bbaa_odBoxOk 10
      ⟨133, 135, 8, 44, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od10_38 :
    m9t08_04bbaa_odBoxOk 10
      ⟨135, 137, 8, 44, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od10_39 :
    m9t08_04bbaa_odBoxOk 10
      ⟨137, 139, 8, 43, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od10_40 :
    m9t08_04bbaa_odBoxOk 10
      ⟨139, 141, 8, 43, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od10_41 :
    m9t08_04bbaa_odBoxOk 10
      ⟨141, 143, 8, 43, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od10_42 :
    m9t08_04bbaa_odBoxOk 10
      ⟨143, 145, 8, 43, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od10_43 :
    m9t08_04bbaa_odBoxOk 10
      ⟨145, 149, 8, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od10_44 :
    m9t08_04bbaa_odBoxOk 10
      ⟨149, 153, 8, 42, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od10_45 :
    m9t08_04bbaa_odBoxOk 10
      ⟨153, 157, 8, 41, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od10_46 :
    m9t08_04bbaa_odBoxOk 10
      ⟨157, 161, 8, 41, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od10_47 :
    m9t08_04bbaa_odBoxOk 10
      ⟨161, 165, 8, 40, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od10_48 :
    m9t08_04bbaa_odBoxOk 10
      ⟨165, 169, 8, 40, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od10_49 :
    m9t08_04bbaa_odBoxOk 10
      ⟨169, 173, 8, 39, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od10_50 :
    m9t08_04bbaa_odBoxOk 10
      ⟨173, 177, 8, 39, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od10_51 :
    m9t08_04bbaa_odBoxOk 10
      ⟨177, 181, 8, 38, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od10_52 :
    m9t08_04bbaa_odBoxOk 10
      ⟨181, 185, 8, 38, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od10_53 :
    m9t08_04bbaa_odBoxOk 10
      ⟨185, 189, 8, 37, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od10_54 :
    m9t08_04bbaa_odBoxOk 10
      ⟨189, 193, 8, 37, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od10_55 :
    m9t08_04bbaa_odBoxOk 10
      ⟨193, 197, 8, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od10_56 :
    m9t08_04bbaa_odBoxOk 10
      ⟨197, 201, 8, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od10_57 :
    m9t08_04bbaa_odBoxOk 10
      ⟨201, 205, 8, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od10_58 :
    m9t08_04bbaa_odBoxOk 10
      ⟨205, 213, 8, 35, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od10_59 :
    m9t08_04bbaa_odBoxOk 10
      ⟨213, 221, 8, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od10_60 :
    m9t08_04bbaa_odBoxOk 10
      ⟨221, 229, 8, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od10_61 :
    m9t08_04bbaa_odBoxOk 10
      ⟨229, 237, 8, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od10_62 :
    m9t08_04bbaa_odBoxOk 10
      ⟨237, 245, 8, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od10_63 :
    m9t08_04bbaa_odBoxOk 10
      ⟨245, 253, 8, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od10_64 :
    m9t08_04bbaa_odBoxOk 10
      ⟨253, 261, 8, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od10_65 :
    m9t08_04bbaa_odBoxOk 10
      ⟨261, 269, 8, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od10_66 :
    m9t08_04bbaa_odBoxOk 10
      ⟨269, 277, 8, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od10_67 :
    m9t08_04bbaa_odBoxOk 10
      ⟨277, 285, 8, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od10_68 :
    m9t08_04bbaa_odBoxOk 10
      ⟨285, 293, 8, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od10_69 :
    m9t08_04bbaa_odBoxOk 10
      ⟨293, 301, 8, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od10_70 :
    m9t08_04bbaa_odBoxOk 10
      ⟨301, 309, 8, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od10_71 :
    m9t08_04bbaa_odBoxOk 10
      ⟨309, 317, 8, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od10_72 :
    m9t08_04bbaa_odBoxOk 10
      ⟨317, 325, 8, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od10_73 :
    m9t08_04bbaa_odBoxOk 10
      ⟨325, 333, 8, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od10_74 :
    m9t08_04bbaa_odBoxOk 10
      ⟨333, 341, 8, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od10_75 :
    m9t08_04bbaa_odBoxOk 10
      ⟨341, 357, 8, 18, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od10_76 :
    m9t08_04bbaa_odBoxOk 10
      ⟨357, 373, 8, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od10_77 :
    m9t08_04bbaa_odBoxOk 10
      ⟨373, 389, 8, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od10_78 :
    m9t08_04bbaa_odBoxOk 10
      ⟨389, 405, 8, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od10_79 :
    m9t08_04bbaa_odBoxOk 10
      ⟨405, 421, 8, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od10_80 :
    m9t08_04bbaa_odBoxOk 10
      ⟨421, 437, 8, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od10_81 :
    m9t08_04bbaa_odBoxOk 10
      ⟨437, 453, 8, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od10_82 :
    m9t08_04bbaa_odBoxOk 10
      ⟨906, 933, 16, 4, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od10_83 :
    m9t08_04bbaa_odBoxOk 10
      ⟨933, 960, 16, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od10_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_04bbaa_pPos m9t08_04bbaa_pNeg m9t08_04bbaa_pPosCol m9t08_04bbaa_pNegCol
      4134 4135 11184 11186 8000 10
      60 1
      221 8 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_04bbaa_pPos m9t08_04bbaa_pNeg m9t08_04bbaa_pPosCol m9t08_04bbaa_pNegCol
      4134 4135 11184 11186 8000 10
      60 1
      11 1 (m9t08_04bbaa_od10_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od10_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od10_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od10_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od10_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od10_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od10_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od10_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od10_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od10_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od10_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od10_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od10_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od10_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od10_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od10_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od10_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od10_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od10_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od10_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od10_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od10_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od10_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od10_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od10_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od10_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od10_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od10_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od10_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od10_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od10_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od10_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od10_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od10_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od10_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od10_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od10_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od10_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od10_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od10_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od10_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od10_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od10_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od10_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od10_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od10_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od10_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od10_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od10_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od10_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od10_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od10_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od10_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od10_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od10_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od10_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od10_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od10_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od10_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od10_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od10_59 <|
  hr
private theorem m9t08_04bbaa_od10_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_04bbaa_pPos m9t08_04bbaa_pNeg m9t08_04bbaa_pPosCol m9t08_04bbaa_pNegCol
      4134 4135 11184 11186 8000 10
      60 1
      221 8 m9t08_04bbaa_od10_boxes_c1 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od10_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od10_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od10_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od10_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od10_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od10_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od10_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od10_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od10_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od10_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od10_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od10_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od10_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od10_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od10_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od10_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od10_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od10_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od10_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od10_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od10_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od10_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od10_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od10_83 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m9t08_04bbaa_od10_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_04bbaa_pPos m9t08_04bbaa_pNeg m9t08_04bbaa_pPosCol m9t08_04bbaa_pNegCol
      4134 4135 11184 11186 8000 10
      60 1
      11 1 m9t08_04bbaa_od10_boxes = true :=
  m9t08_04bbaa_od10_ok_s0 <|
  m9t08_04bbaa_od10_ok_last

private theorem m9t08_04bbaa_od11_0 :
    m9t08_04bbaa_odBoxOk 11
      ⟨96, 97, 8, 48, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od11_1 :
    m9t08_04bbaa_odBoxOk 11
      ⟨97, 98, 8, 48, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od11_2 :
    m9t08_04bbaa_odBoxOk 11
      ⟨98, 99, 8, 48, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od11_3 :
    m9t08_04bbaa_odBoxOk 11
      ⟨99, 100, 8, 48, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od11_4 :
    m9t08_04bbaa_odBoxOk 11
      ⟨200, 201, 16, 48, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od11_5 :
    m9t08_04bbaa_odBoxOk 11
      ⟨201, 202, 16, 48, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od11_6 :
    m9t08_04bbaa_odBoxOk 11
      ⟨202, 203, 16, 48, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od11_7 :
    m9t08_04bbaa_odBoxOk 11
      ⟨203, 204, 16, 48, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od11_8 :
    m9t08_04bbaa_odBoxOk 11
      ⟨204, 205, 16, 48, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od11_9 :
    m9t08_04bbaa_odBoxOk 11
      ⟨205, 207, 16, 48, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od11_10 :
    m9t08_04bbaa_odBoxOk 11
      ⟨207, 209, 16, 48, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od11_11 :
    m9t08_04bbaa_odBoxOk 11
      ⟨209, 211, 16, 47, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od11_12 :
    m9t08_04bbaa_odBoxOk 11
      ⟨211, 213, 16, 47, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od11_13 :
    m9t08_04bbaa_odBoxOk 11
      ⟨213, 215, 16, 47, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od11_14 :
    m9t08_04bbaa_odBoxOk 11
      ⟨215, 219, 16, 47, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od11_15 :
    m9t08_04bbaa_odBoxOk 11
      ⟨219, 223, 16, 47, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od11_16 :
    m9t08_04bbaa_odBoxOk 11
      ⟨223, 227, 16, 47, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od11_17 :
    m9t08_04bbaa_odBoxOk 11
      ⟨227, 231, 16, 46, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od11_18 :
    m9t08_04bbaa_odBoxOk 11
      ⟨231, 235, 16, 46, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od11_19 :
    m9t08_04bbaa_odBoxOk 11
      ⟨235, 239, 16, 46, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od11_20 :
    m9t08_04bbaa_odBoxOk 11
      ⟨239, 243, 16, 46, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od11_21 :
    m9t08_04bbaa_odBoxOk 11
      ⟨243, 251, 16, 45, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od11_22 :
    m9t08_04bbaa_odBoxOk 11
      ⟨251, 259, 16, 45, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od11_23 :
    m9t08_04bbaa_odBoxOk 11
      ⟨259, 267, 16, 44, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od11_24 :
    m9t08_04bbaa_odBoxOk 11
      ⟨267, 275, 16, 44, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od11_25 :
    m9t08_04bbaa_odBoxOk 11
      ⟨275, 283, 16, 43, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od11_26 :
    m9t08_04bbaa_odBoxOk 11
      ⟨283, 291, 16, 43, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od11_27 :
    m9t08_04bbaa_odBoxOk 11
      ⟨291, 299, 16, 42, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od11_28 :
    m9t08_04bbaa_odBoxOk 11
      ⟨299, 307, 16, 42, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od11_29 :
    m9t08_04bbaa_odBoxOk 11
      ⟨307, 315, 16, 41, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od11_30 :
    m9t08_04bbaa_odBoxOk 11
      ⟨315, 323, 16, 41, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od11_31 :
    m9t08_04bbaa_odBoxOk 11
      ⟨323, 331, 16, 40, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od11_32 :
    m9t08_04bbaa_odBoxOk 11
      ⟨331, 339, 16, 40, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od11_33 :
    m9t08_04bbaa_odBoxOk 11
      ⟨339, 347, 16, 39, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od11_34 :
    m9t08_04bbaa_odBoxOk 11
      ⟨347, 355, 16, 39, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od11_35 :
    m9t08_04bbaa_odBoxOk 11
      ⟨355, 363, 16, 38, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od11_36 :
    m9t08_04bbaa_odBoxOk 11
      ⟨363, 371, 16, 38, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od11_37 :
    m9t08_04bbaa_odBoxOk 11
      ⟨371, 387, 16, 37, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od11_38 :
    m9t08_04bbaa_odBoxOk 11
      ⟨387, 403, 16, 36, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od11_39 :
    m9t08_04bbaa_odBoxOk 11
      ⟨403, 419, 16, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od11_40 :
    m9t08_04bbaa_odBoxOk 11
      ⟨419, 435, 16, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od11_41 :
    m9t08_04bbaa_odBoxOk 11
      ⟨435, 451, 16, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od11_42 :
    m9t08_04bbaa_odBoxOk 11
      ⟨451, 467, 16, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od11_43 :
    m9t08_04bbaa_odBoxOk 11
      ⟨467, 483, 16, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od11_44 :
    m9t08_04bbaa_odBoxOk 11
      ⟨483, 499, 16, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od11_45 :
    m9t08_04bbaa_odBoxOk 11
      ⟨499, 515, 16, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od11_46 :
    m9t08_04bbaa_odBoxOk 11
      ⟨515, 531, 16, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od11_47 :
    m9t08_04bbaa_odBoxOk 11
      ⟨531, 547, 16, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od11_48 :
    m9t08_04bbaa_odBoxOk 11
      ⟨547, 563, 16, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od11_49 :
    m9t08_04bbaa_odBoxOk 11
      ⟨563, 579, 16, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od11_50 :
    m9t08_04bbaa_odBoxOk 11
      ⟨579, 595, 16, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od11_51 :
    m9t08_04bbaa_odBoxOk 11
      ⟨595, 611, 16, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od11_52 :
    m9t08_04bbaa_odBoxOk 11
      ⟨611, 627, 16, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od11_53 :
    m9t08_04bbaa_odBoxOk 11
      ⟨627, 659, 16, 21, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od11_54 :
    m9t08_04bbaa_odBoxOk 11
      ⟨659, 691, 16, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od11_55 :
    m9t08_04bbaa_odBoxOk 11
      ⟨691, 723, 16, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od11_56 :
    m9t08_04bbaa_odBoxOk 11
      ⟨723, 755, 16, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od11_57 :
    m9t08_04bbaa_odBoxOk 11
      ⟨755, 787, 16, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od11_58 :
    m9t08_04bbaa_odBoxOk 11
      ⟨787, 819, 16, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od11_59 :
    m9t08_04bbaa_odBoxOk 11
      ⟨819, 851, 16, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od11_60 :
    m9t08_04bbaa_odBoxOk 11
      ⟨851, 883, 16, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od11_61 :
    m9t08_04bbaa_odBoxOk 11
      ⟨883, 915, 16, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od11_62 :
    m9t08_04bbaa_odBoxOk 11
      ⟨915, 960, 16, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem m9t08_04bbaa_od11_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_04bbaa_pPos m9t08_04bbaa_pNeg m9t08_04bbaa_pPosCol m9t08_04bbaa_pNegCol
      4134 4135 11184 11186 8000 11
      60 1 12 1 m9t08_04bbaa_od11_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od11_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od11_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od11_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od11_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od11_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od11_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od11_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od11_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od11_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od11_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od11_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od11_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od11_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od11_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od11_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od11_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od11_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od11_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od11_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od11_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od11_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od11_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od11_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od11_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od11_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od11_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od11_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od11_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od11_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od11_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od11_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od11_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od11_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od11_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od11_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od11_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od11_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od11_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od11_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od11_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od11_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od11_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od11_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od11_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od11_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od11_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od11_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od11_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od11_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od11_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od11_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od11_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od11_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od11_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od11_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od11_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od11_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od11_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od11_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od11_59 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od11_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od11_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od11_62 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
