/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM5A13bCore

/-!
# Mixed Odd Chunk 2 for `[0.5105,0.512]x[1.195,1.2]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [3..3]` for `m5a_13b` (`Λ = 9`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m5a_13b_od3_0 :
    m5a_13b_odBoxOk 3
      ⟨64, 65, 16, 36, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m5a_13b_od3_1 :
    m5a_13b_odBoxOk 3
      ⟨65, 66, 16, 36, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m5a_13b_od3_2 :
    m5a_13b_odBoxOk 3
      ⟨66, 67, 16, 36, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m5a_13b_od3_3 :
    m5a_13b_odBoxOk 3
      ⟨67, 68, 16, 36, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m5a_13b_od3_4 :
    m5a_13b_odBoxOk 3
      ⟨68, 69, 16, 36, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m5a_13b_od3_5 :
    m5a_13b_odBoxOk 3
      ⟨69, 70, 16, 36, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m5a_13b_od3_6 :
    m5a_13b_odBoxOk 3
      ⟨70, 71, 16, 36, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m5a_13b_od3_7 :
    m5a_13b_odBoxOk 3
      ⟨71, 72, 16, 36, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m5a_13b_od3_8 :
    m5a_13b_odBoxOk 3
      ⟨144, 145, 32, 36, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_13b_od3_9 :
    m5a_13b_odBoxOk 3
      ⟨145, 146, 32, 36, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_13b_od3_10 :
    m5a_13b_odBoxOk 3
      ⟨146, 147, 32, 36, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_13b_od3_11 :
    m5a_13b_odBoxOk 3
      ⟨147, 148, 32, 36, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_13b_od3_12 :
    m5a_13b_odBoxOk 3
      ⟨148, 149, 32, 36, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_13b_od3_13 :
    m5a_13b_odBoxOk 3
      ⟨149, 150, 32, 36, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_13b_od3_14 :
    m5a_13b_odBoxOk 3
      ⟨150, 151, 32, 36, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_13b_od3_15 :
    m5a_13b_odBoxOk 3
      ⟨151, 153, 32, 36, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_13b_od3_16 :
    m5a_13b_odBoxOk 3
      ⟨153, 155, 32, 36, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_13b_od3_17 :
    m5a_13b_odBoxOk 3
      ⟨155, 157, 32, 36, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_13b_od3_18 :
    m5a_13b_odBoxOk 3
      ⟨157, 159, 32, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_13b_od3_19 :
    m5a_13b_odBoxOk 3
      ⟨159, 161, 32, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_13b_od3_20 :
    m5a_13b_odBoxOk 3
      ⟨161, 163, 32, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_13b_od3_21 :
    m5a_13b_odBoxOk 3
      ⟨163, 165, 32, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_13b_od3_22 :
    m5a_13b_odBoxOk 3
      ⟨165, 169, 32, 35, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_13b_od3_23 :
    m5a_13b_odBoxOk 3
      ⟨169, 173, 32, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_13b_od3_24 :
    m5a_13b_odBoxOk 3
      ⟨173, 177, 32, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_13b_od3_25 :
    m5a_13b_odBoxOk 3
      ⟨177, 181, 32, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_13b_od3_26 :
    m5a_13b_odBoxOk 3
      ⟨181, 185, 32, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_13b_od3_27 :
    m5a_13b_odBoxOk 3
      ⟨185, 189, 32, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_13b_od3_28 :
    m5a_13b_odBoxOk 3
      ⟨189, 193, 32, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_13b_od3_29 :
    m5a_13b_odBoxOk 3
      ⟨193, 197, 32, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_13b_od3_30 :
    m5a_13b_odBoxOk 3
      ⟨197, 201, 32, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_13b_od3_31 :
    m5a_13b_odBoxOk 3
      ⟨201, 205, 32, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_13b_od3_32 :
    m5a_13b_odBoxOk 3
      ⟨205, 209, 32, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_13b_od3_33 :
    m5a_13b_odBoxOk 3
      ⟨209, 213, 32, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_13b_od3_34 :
    m5a_13b_odBoxOk 3
      ⟨213, 217, 32, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_13b_od3_35 :
    m5a_13b_odBoxOk 3
      ⟨217, 221, 32, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_13b_od3_36 :
    m5a_13b_odBoxOk 3
      ⟨221, 225, 32, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_13b_od3_37 :
    m5a_13b_odBoxOk 3
      ⟨225, 229, 32, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_13b_od3_38 :
    m5a_13b_odBoxOk 3
      ⟨229, 233, 32, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_13b_od3_39 :
    m5a_13b_odBoxOk 3
      ⟨233, 237, 32, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_13b_od3_40 :
    m5a_13b_odBoxOk 3
      ⟨237, 245, 32, 33, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_13b_od3_41 :
    m5a_13b_odBoxOk 3
      ⟨245, 253, 32, 33, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_13b_od3_42 :
    m5a_13b_odBoxOk 3
      ⟨253, 261, 32, 33, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_13b_od3_43 :
    m5a_13b_odBoxOk 3
      ⟨261, 269, 32, 32, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_13b_od3_44 :
    m5a_13b_odBoxOk 3
      ⟨269, 277, 32, 32, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_13b_od3_45 :
    m5a_13b_odBoxOk 3
      ⟨277, 285, 32, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_13b_od3_46 :
    m5a_13b_odBoxOk 3
      ⟨285, 293, 32, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_13b_od3_47 :
    m5a_13b_odBoxOk 3
      ⟨293, 301, 32, 31, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_13b_od3_48 :
    m5a_13b_odBoxOk 3
      ⟨301, 317, 32, 31, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_13b_od3_49 :
    m5a_13b_odBoxOk 3
      ⟨317, 333, 32, 31, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_13b_od3_50 :
    m5a_13b_odBoxOk 3
      ⟨333, 349, 32, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_13b_od3_51 :
    m5a_13b_odBoxOk 3
      ⟨349, 365, 32, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_13b_od3_52 :
    m5a_13b_odBoxOk 3
      ⟨365, 381, 32, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_13b_od3_53 :
    m5a_13b_odBoxOk 3
      ⟨381, 413, 32, 29, 10, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_13b_od3_54 :
    m5a_13b_odBoxOk 3
      ⟨413, 445, 32, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_13b_od3_55 :
    m5a_13b_odBoxOk 3
      ⟨445, 477, 32, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_13b_od3_56 :
    m5a_13b_odBoxOk 3
      ⟨477, 509, 32, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_13b_od3_57 :
    m5a_13b_odBoxOk 3
      ⟨509, 541, 32, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_13b_od3_58 :
    m5a_13b_odBoxOk 3
      ⟨541, 573, 32, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_13b_od3_59 :
    m5a_13b_odBoxOk 3
      ⟨573, 637, 32, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_13b_od3_60 :
    m5a_13b_odBoxOk 3
      ⟨637, 701, 32, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_13b_od3_61 :
    m5a_13b_odBoxOk 3
      ⟨701, 765, 32, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_13b_od3_62 :
    m5a_13b_odBoxOk 3
      ⟨765, 829, 32, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_13b_od3_63 :
    m5a_13b_odBoxOk 3
      ⟨829, 893, 32, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_13b_od3_64 :
    m5a_13b_odBoxOk 3
      ⟨893, 957, 32, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_13b_od3_65 :
    m5a_13b_odBoxOk 3
      ⟨957, 1085, 32, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_13b_od3_66 :
    m5a_13b_odBoxOk 3
      ⟨1085, 1213, 32, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_13b_od3_67 :
    m5a_13b_odBoxOk 3
      ⟨1213, 1280, 32, 3, 2, 0, false⟩ = true := by
  decide +kernel
theorem m5a_13b_od3_ok :
    checkOddSpinBoxesFast s25_scale 9 s25_sqrt2I
      m5a_13b_pPos m5a_13b_pNeg m5a_13b_pPosCol m5a_13b_pNegCol
      1021 1024 2390 2400 2000 3
      40 1 4 1 m5a_13b_od3_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_13b_od3_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_13b_od3_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_13b_od3_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_13b_od3_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_13b_od3_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_13b_od3_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_13b_od3_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_13b_od3_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_13b_od3_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_13b_od3_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_13b_od3_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_13b_od3_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_13b_od3_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_13b_od3_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_13b_od3_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_13b_od3_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_13b_od3_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_13b_od3_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_13b_od3_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_13b_od3_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_13b_od3_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_13b_od3_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_13b_od3_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_13b_od3_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_13b_od3_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_13b_od3_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_13b_od3_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_13b_od3_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_13b_od3_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_13b_od3_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_13b_od3_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_13b_od3_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_13b_od3_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_13b_od3_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_13b_od3_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_13b_od3_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_13b_od3_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_13b_od3_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_13b_od3_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_13b_od3_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_13b_od3_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_13b_od3_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_13b_od3_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_13b_od3_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_13b_od3_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_13b_od3_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_13b_od3_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_13b_od3_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_13b_od3_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_13b_od3_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_13b_od3_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_13b_od3_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_13b_od3_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_13b_od3_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_13b_od3_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_13b_od3_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_13b_od3_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_13b_od3_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_13b_od3_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_13b_od3_59 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_13b_od3_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_13b_od3_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_13b_od3_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_13b_od3_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_13b_od3_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_13b_od3_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_13b_od3_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_13b_od3_67 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
