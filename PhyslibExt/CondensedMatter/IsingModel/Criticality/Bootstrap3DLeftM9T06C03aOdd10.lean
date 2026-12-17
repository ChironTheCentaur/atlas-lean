/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T06C03aCore

/-!
# Mixed Odd Chunk 10 for `[0.516938,0.516969]x[1.396437,1.3965]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [10..11]` for `m9t06c_03a` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9t06c_03a_od10_0 :
    m9t06c_03a_odBoxOk 10
      ⟨88, 89, 8, 37, 7, 0, true⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od10_1 :
    m9t06c_03a_odBoxOk 10
      ⟨89, 90, 8, 37, 7, 0, true⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od10_2 :
    m9t06c_03a_odBoxOk 10
      ⟨90, 91, 8, 37, 7, 0, true⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od10_3 :
    m9t06c_03a_odBoxOk 10
      ⟨91, 92, 8, 37, 8, 0, true⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od10_4 :
    m9t06c_03a_odBoxOk 10
      ⟨92, 93, 8, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od10_5 :
    m9t06c_03a_odBoxOk 10
      ⟨93, 94, 8, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od10_6 :
    m9t06c_03a_odBoxOk 10
      ⟨94, 95, 8, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od10_7 :
    m9t06c_03a_odBoxOk 10
      ⟨95, 96, 8, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od10_8 :
    m9t06c_03a_odBoxOk 10
      ⟨96, 97, 8, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od10_9 :
    m9t06c_03a_odBoxOk 10
      ⟨97, 98, 8, 36, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od10_10 :
    m9t06c_03a_odBoxOk 10
      ⟨196, 197, 16, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od10_11 :
    m9t06c_03a_odBoxOk 10
      ⟨197, 198, 16, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od10_12 :
    m9t06c_03a_odBoxOk 10
      ⟨198, 199, 16, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od10_13 :
    m9t06c_03a_odBoxOk 10
      ⟨199, 200, 16, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od10_14 :
    m9t06c_03a_odBoxOk 10
      ⟨200, 201, 16, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od10_15 :
    m9t06c_03a_odBoxOk 10
      ⟨201, 202, 16, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od10_16 :
    m9t06c_03a_odBoxOk 10
      ⟨202, 203, 16, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od10_17 :
    m9t06c_03a_odBoxOk 10
      ⟨203, 204, 16, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od10_18 :
    m9t06c_03a_odBoxOk 10
      ⟨204, 205, 16, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od10_19 :
    m9t06c_03a_odBoxOk 10
      ⟨205, 207, 16, 36, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od10_20 :
    m9t06c_03a_odBoxOk 10
      ⟨207, 209, 16, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od10_21 :
    m9t06c_03a_odBoxOk 10
      ⟨209, 211, 16, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od10_22 :
    m9t06c_03a_odBoxOk 10
      ⟨211, 213, 16, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od10_23 :
    m9t06c_03a_odBoxOk 10
      ⟨213, 215, 16, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od10_24 :
    m9t06c_03a_odBoxOk 10
      ⟨215, 217, 16, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od10_25 :
    m9t06c_03a_odBoxOk 10
      ⟨217, 219, 16, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od10_26 :
    m9t06c_03a_odBoxOk 10
      ⟨219, 221, 16, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od10_27 :
    m9t06c_03a_odBoxOk 10
      ⟨221, 223, 16, 35, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od10_28 :
    m9t06c_03a_odBoxOk 10
      ⟨223, 225, 16, 35, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od10_29 :
    m9t06c_03a_odBoxOk 10
      ⟨225, 227, 16, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od10_30 :
    m9t06c_03a_odBoxOk 10
      ⟨227, 229, 16, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od10_31 :
    m9t06c_03a_odBoxOk 10
      ⟨229, 231, 16, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od10_32 :
    m9t06c_03a_odBoxOk 10
      ⟨231, 233, 16, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od10_33 :
    m9t06c_03a_odBoxOk 10
      ⟨233, 235, 16, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od10_34 :
    m9t06c_03a_odBoxOk 10
      ⟨235, 237, 16, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od10_35 :
    m9t06c_03a_odBoxOk 10
      ⟨237, 241, 16, 34, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od10_36 :
    m9t06c_03a_odBoxOk 10
      ⟨241, 245, 16, 33, 9, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od10_37 :
    m9t06c_03a_odBoxOk 10
      ⟨245, 249, 16, 33, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od10_38 :
    m9t06c_03a_odBoxOk 10
      ⟨249, 253, 16, 33, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od10_39 :
    m9t06c_03a_odBoxOk 10
      ⟨253, 257, 16, 33, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od10_40 :
    m9t06c_03a_odBoxOk 10
      ⟨257, 261, 16, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od10_41 :
    m9t06c_03a_odBoxOk 10
      ⟨261, 265, 16, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od10_42 :
    m9t06c_03a_odBoxOk 10
      ⟨265, 269, 16, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od10_43 :
    m9t06c_03a_odBoxOk 10
      ⟨269, 273, 16, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od10_44 :
    m9t06c_03a_odBoxOk 10
      ⟨273, 277, 16, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od10_45 :
    m9t06c_03a_odBoxOk 10
      ⟨277, 281, 16, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od10_46 :
    m9t06c_03a_odBoxOk 10
      ⟨281, 285, 16, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od10_47 :
    m9t06c_03a_odBoxOk 10
      ⟨285, 289, 16, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od10_48 :
    m9t06c_03a_odBoxOk 10
      ⟨289, 293, 16, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od10_49 :
    m9t06c_03a_odBoxOk 10
      ⟨293, 301, 16, 30, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od10_50 :
    m9t06c_03a_odBoxOk 10
      ⟨301, 309, 16, 30, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od10_51 :
    m9t06c_03a_odBoxOk 10
      ⟨309, 317, 16, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od10_52 :
    m9t06c_03a_odBoxOk 10
      ⟨317, 325, 16, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od10_53 :
    m9t06c_03a_odBoxOk 10
      ⟨325, 333, 16, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od10_54 :
    m9t06c_03a_odBoxOk 10
      ⟨333, 341, 16, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od10_55 :
    m9t06c_03a_odBoxOk 10
      ⟨341, 349, 16, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od10_56 :
    m9t06c_03a_odBoxOk 10
      ⟨349, 357, 16, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od10_57 :
    m9t06c_03a_odBoxOk 10
      ⟨357, 365, 16, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od10_58 :
    m9t06c_03a_odBoxOk 10
      ⟨365, 373, 16, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od10_59 :
    m9t06c_03a_odBoxOk 10
      ⟨373, 381, 16, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od10_60 :
    m9t06c_03a_odBoxOk 10
      ⟨381, 389, 16, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od10_61 :
    m9t06c_03a_odBoxOk 10
      ⟨389, 397, 16, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od10_62 :
    m9t06c_03a_odBoxOk 10
      ⟨397, 413, 16, 24, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od10_63 :
    m9t06c_03a_odBoxOk 10
      ⟨413, 429, 16, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od10_64 :
    m9t06c_03a_odBoxOk 10
      ⟨429, 445, 16, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od10_65 :
    m9t06c_03a_odBoxOk 10
      ⟨445, 461, 16, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od10_66 :
    m9t06c_03a_odBoxOk 10
      ⟨461, 477, 16, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od10_67 :
    m9t06c_03a_odBoxOk 10
      ⟨477, 493, 16, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od10_68 :
    m9t06c_03a_odBoxOk 10
      ⟨493, 509, 16, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od10_69 :
    m9t06c_03a_odBoxOk 10
      ⟨509, 525, 16, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od10_70 :
    m9t06c_03a_odBoxOk 10
      ⟨525, 541, 16, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od10_71 :
    m9t06c_03a_odBoxOk 10
      ⟨541, 557, 16, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od10_72 :
    m9t06c_03a_odBoxOk 10
      ⟨557, 573, 16, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od10_73 :
    m9t06c_03a_odBoxOk 10
      ⟨573, 589, 16, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od10_74 :
    m9t06c_03a_odBoxOk 10
      ⟨589, 605, 16, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od10_75 :
    m9t06c_03a_odBoxOk 10
      ⟨605, 621, 16, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od10_76 :
    m9t06c_03a_odBoxOk 10
      ⟨621, 637, 16, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od10_77 :
    m9t06c_03a_odBoxOk 10
      ⟨637, 653, 16, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od10_78 :
    m9t06c_03a_odBoxOk 10
      ⟨653, 685, 16, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od10_79 :
    m9t06c_03a_odBoxOk 10
      ⟨685, 717, 16, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od10_80 :
    m9t06c_03a_odBoxOk 10
      ⟨1434, 1485, 32, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od10_81 :
    m9t06c_03a_odBoxOk 10
      ⟨1485, 1536, 32, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od10_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t06c_03a_pPos m9t06c_03a_pNeg m9t06c_03a_pPosCol m9t06c_03a_pNegCol
      16542 16543 44686 44688 32000 10
      48 1
      381 16 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t06c_03a_pPos m9t06c_03a_pNeg m9t06c_03a_pPosCol m9t06c_03a_pNegCol
      16542 16543 44686 44688 32000 10
      48 1
      11 1 (m9t06c_03a_od10_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od10_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od10_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od10_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od10_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od10_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od10_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od10_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od10_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od10_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od10_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od10_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od10_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od10_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od10_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od10_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od10_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od10_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od10_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od10_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od10_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od10_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od10_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od10_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od10_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od10_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od10_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od10_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od10_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od10_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od10_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od10_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od10_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od10_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od10_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od10_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od10_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od10_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od10_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od10_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od10_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od10_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od10_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od10_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od10_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od10_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od10_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od10_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od10_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od10_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od10_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od10_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od10_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od10_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od10_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od10_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od10_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od10_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od10_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od10_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od10_59 <|
  hr
private theorem m9t06c_03a_od10_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t06c_03a_pPos m9t06c_03a_pNeg m9t06c_03a_pPosCol m9t06c_03a_pNegCol
      16542 16543 44686 44688 32000 10
      48 1
      381 16 m9t06c_03a_od10_boxes_c1 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od10_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od10_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od10_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od10_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od10_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od10_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od10_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od10_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od10_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od10_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od10_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od10_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od10_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od10_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od10_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od10_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od10_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od10_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od10_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od10_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od10_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od10_81 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m9t06c_03a_od10_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t06c_03a_pPos m9t06c_03a_pNeg m9t06c_03a_pPosCol m9t06c_03a_pNegCol
      16542 16543 44686 44688 32000 10
      48 1
      11 1 m9t06c_03a_od10_boxes = true :=
  m9t06c_03a_od10_ok_s0 <|
  m9t06c_03a_od10_ok_last

private theorem m9t06c_03a_od11_0 :
    m9t06c_03a_odBoxOk 11
      ⟨96, 97, 8, 36, 9, 4, true⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od11_1 :
    m9t06c_03a_odBoxOk 11
      ⟨97, 98, 8, 36, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od11_2 :
    m9t06c_03a_odBoxOk 11
      ⟨98, 99, 8, 36, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od11_3 :
    m9t06c_03a_odBoxOk 11
      ⟨99, 100, 8, 36, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od11_4 :
    m9t06c_03a_odBoxOk 11
      ⟨200, 201, 16, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od11_5 :
    m9t06c_03a_odBoxOk 11
      ⟨201, 202, 16, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od11_6 :
    m9t06c_03a_odBoxOk 11
      ⟨202, 203, 16, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od11_7 :
    m9t06c_03a_odBoxOk 11
      ⟨203, 205, 16, 36, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od11_8 :
    m9t06c_03a_odBoxOk 11
      ⟨205, 207, 16, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od11_9 :
    m9t06c_03a_odBoxOk 11
      ⟨207, 209, 16, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od11_10 :
    m9t06c_03a_odBoxOk 11
      ⟨209, 211, 16, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od11_11 :
    m9t06c_03a_odBoxOk 11
      ⟨211, 213, 16, 35, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od11_12 :
    m9t06c_03a_odBoxOk 11
      ⟨213, 215, 16, 35, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od11_13 :
    m9t06c_03a_odBoxOk 11
      ⟨215, 219, 16, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od11_14 :
    m9t06c_03a_odBoxOk 11
      ⟨219, 223, 16, 35, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od11_15 :
    m9t06c_03a_odBoxOk 11
      ⟨223, 227, 16, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od11_16 :
    m9t06c_03a_odBoxOk 11
      ⟨227, 231, 16, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od11_17 :
    m9t06c_03a_odBoxOk 11
      ⟨231, 235, 16, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od11_18 :
    m9t06c_03a_odBoxOk 11
      ⟨235, 239, 16, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od11_19 :
    m9t06c_03a_odBoxOk 11
      ⟨239, 243, 16, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od11_20 :
    m9t06c_03a_odBoxOk 11
      ⟨243, 251, 16, 33, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od11_21 :
    m9t06c_03a_odBoxOk 11
      ⟨251, 259, 16, 33, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od11_22 :
    m9t06c_03a_odBoxOk 11
      ⟨259, 267, 16, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od11_23 :
    m9t06c_03a_odBoxOk 11
      ⟨267, 275, 16, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od11_24 :
    m9t06c_03a_odBoxOk 11
      ⟨275, 283, 16, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od11_25 :
    m9t06c_03a_odBoxOk 11
      ⟨283, 291, 16, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od11_26 :
    m9t06c_03a_odBoxOk 11
      ⟨291, 299, 16, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od11_27 :
    m9t06c_03a_odBoxOk 11
      ⟨299, 307, 16, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od11_28 :
    m9t06c_03a_odBoxOk 11
      ⟨307, 315, 16, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od11_29 :
    m9t06c_03a_odBoxOk 11
      ⟨315, 323, 16, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od11_30 :
    m9t06c_03a_odBoxOk 11
      ⟨323, 331, 16, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od11_31 :
    m9t06c_03a_odBoxOk 11
      ⟨331, 339, 16, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od11_32 :
    m9t06c_03a_odBoxOk 11
      ⟨339, 347, 16, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od11_33 :
    m9t06c_03a_odBoxOk 11
      ⟨347, 355, 16, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od11_34 :
    m9t06c_03a_odBoxOk 11
      ⟨355, 371, 16, 26, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od11_35 :
    m9t06c_03a_odBoxOk 11
      ⟨371, 387, 16, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od11_36 :
    m9t06c_03a_odBoxOk 11
      ⟨387, 403, 16, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od11_37 :
    m9t06c_03a_odBoxOk 11
      ⟨403, 419, 16, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od11_38 :
    m9t06c_03a_odBoxOk 11
      ⟨419, 435, 16, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od11_39 :
    m9t06c_03a_odBoxOk 11
      ⟨435, 451, 16, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od11_40 :
    m9t06c_03a_odBoxOk 11
      ⟨451, 467, 16, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od11_41 :
    m9t06c_03a_odBoxOk 11
      ⟨467, 483, 16, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od11_42 :
    m9t06c_03a_odBoxOk 11
      ⟨483, 499, 16, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od11_43 :
    m9t06c_03a_odBoxOk 11
      ⟨499, 515, 16, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od11_44 :
    m9t06c_03a_odBoxOk 11
      ⟨515, 531, 16, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od11_45 :
    m9t06c_03a_odBoxOk 11
      ⟨531, 547, 16, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od11_46 :
    m9t06c_03a_odBoxOk 11
      ⟨547, 563, 16, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od11_47 :
    m9t06c_03a_odBoxOk 11
      ⟨563, 579, 16, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od11_48 :
    m9t06c_03a_odBoxOk 11
      ⟨579, 595, 16, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od11_49 :
    m9t06c_03a_odBoxOk 11
      ⟨595, 611, 16, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od11_50 :
    m9t06c_03a_odBoxOk 11
      ⟨611, 643, 16, 10, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od11_51 :
    m9t06c_03a_odBoxOk 11
      ⟨643, 675, 16, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od11_52 :
    m9t06c_03a_odBoxOk 11
      ⟨675, 707, 16, 6, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od11_53 :
    m9t06c_03a_odBoxOk 11
      ⟨1414, 1475, 32, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od11_54 :
    m9t06c_03a_odBoxOk 11
      ⟨1475, 1536, 32, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m9t06c_03a_od11_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t06c_03a_pPos m9t06c_03a_pNeg m9t06c_03a_pPosCol m9t06c_03a_pNegCol
      16542 16543 44686 44688 32000 11
      48 1 12 1 m9t06c_03a_od11_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od11_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od11_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od11_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od11_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od11_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od11_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od11_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od11_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od11_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od11_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od11_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od11_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od11_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od11_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od11_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od11_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od11_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od11_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od11_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od11_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od11_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od11_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od11_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od11_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od11_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od11_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od11_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od11_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od11_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od11_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od11_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od11_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od11_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od11_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od11_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od11_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od11_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od11_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od11_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od11_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od11_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od11_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od11_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od11_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od11_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od11_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od11_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od11_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od11_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od11_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od11_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od11_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od11_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od11_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od11_54 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
