/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7A05aCore

/-!
# Mixed Odd Chunk 9 for `[0.512,0.5135]x[1.225,1.2275]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [9..9]` for `m7a_05a` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m7a_05a_od9_0 :
    m7a_05a_odBoxOk 9
      ⟨80, 81, 8, 38, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_05a_od9_1 :
    m7a_05a_odBoxOk 9
      ⟨81, 82, 8, 38, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_05a_od9_2 :
    m7a_05a_odBoxOk 9
      ⟨164, 165, 16, 38, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_05a_od9_3 :
    m7a_05a_odBoxOk 9
      ⟨165, 166, 16, 38, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_05a_od9_4 :
    m7a_05a_odBoxOk 9
      ⟨166, 167, 16, 38, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_05a_od9_5 :
    m7a_05a_odBoxOk 9
      ⟨167, 168, 16, 38, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_05a_od9_6 :
    m7a_05a_odBoxOk 9
      ⟨168, 169, 16, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_05a_od9_7 :
    m7a_05a_odBoxOk 9
      ⟨169, 170, 16, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_05a_od9_8 :
    m7a_05a_odBoxOk 9
      ⟨170, 171, 16, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_05a_od9_9 :
    m7a_05a_odBoxOk 9
      ⟨171, 172, 16, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_05a_od9_10 :
    m7a_05a_odBoxOk 9
      ⟨172, 173, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_05a_od9_11 :
    m7a_05a_odBoxOk 9
      ⟨173, 174, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_05a_od9_12 :
    m7a_05a_odBoxOk 9
      ⟨174, 175, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_05a_od9_13 :
    m7a_05a_odBoxOk 9
      ⟨175, 177, 16, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_05a_od9_14 :
    m7a_05a_odBoxOk 9
      ⟨177, 179, 16, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_05a_od9_15 :
    m7a_05a_odBoxOk 9
      ⟨179, 181, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_05a_od9_16 :
    m7a_05a_odBoxOk 9
      ⟨181, 183, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_05a_od9_17 :
    m7a_05a_odBoxOk 9
      ⟨183, 185, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_05a_od9_18 :
    m7a_05a_odBoxOk 9
      ⟨185, 187, 16, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_05a_od9_19 :
    m7a_05a_odBoxOk 9
      ⟨187, 189, 16, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_05a_od9_20 :
    m7a_05a_odBoxOk 9
      ⟨189, 193, 16, 37, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_05a_od9_21 :
    m7a_05a_odBoxOk 9
      ⟨193, 197, 16, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_05a_od9_22 :
    m7a_05a_odBoxOk 9
      ⟨197, 201, 16, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_05a_od9_23 :
    m7a_05a_odBoxOk 9
      ⟨201, 205, 16, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_05a_od9_24 :
    m7a_05a_odBoxOk 9
      ⟨205, 209, 16, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_05a_od9_25 :
    m7a_05a_odBoxOk 9
      ⟨209, 213, 16, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_05a_od9_26 :
    m7a_05a_odBoxOk 9
      ⟨213, 217, 16, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_05a_od9_27 :
    m7a_05a_odBoxOk 9
      ⟨217, 221, 16, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_05a_od9_28 :
    m7a_05a_odBoxOk 9
      ⟨221, 225, 16, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_05a_od9_29 :
    m7a_05a_odBoxOk 9
      ⟨225, 229, 16, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_05a_od9_30 :
    m7a_05a_odBoxOk 9
      ⟨229, 237, 16, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_05a_od9_31 :
    m7a_05a_odBoxOk 9
      ⟨237, 245, 16, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_05a_od9_32 :
    m7a_05a_odBoxOk 9
      ⟨245, 253, 16, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_05a_od9_33 :
    m7a_05a_odBoxOk 9
      ⟨253, 261, 16, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_05a_od9_34 :
    m7a_05a_odBoxOk 9
      ⟨261, 269, 16, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_05a_od9_35 :
    m7a_05a_odBoxOk 9
      ⟨269, 277, 16, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_05a_od9_36 :
    m7a_05a_odBoxOk 9
      ⟨277, 285, 16, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_05a_od9_37 :
    m7a_05a_odBoxOk 9
      ⟨285, 293, 16, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_05a_od9_38 :
    m7a_05a_odBoxOk 9
      ⟨293, 301, 16, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_05a_od9_39 :
    m7a_05a_odBoxOk 9
      ⟨301, 309, 16, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_05a_od9_40 :
    m7a_05a_odBoxOk 9
      ⟨309, 317, 16, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_05a_od9_41 :
    m7a_05a_odBoxOk 9
      ⟨317, 325, 16, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_05a_od9_42 :
    m7a_05a_odBoxOk 9
      ⟨325, 341, 16, 28, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_05a_od9_43 :
    m7a_05a_odBoxOk 9
      ⟨341, 357, 16, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_05a_od9_44 :
    m7a_05a_odBoxOk 9
      ⟨357, 373, 16, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_05a_od9_45 :
    m7a_05a_odBoxOk 9
      ⟨373, 389, 16, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_05a_od9_46 :
    m7a_05a_odBoxOk 9
      ⟨389, 405, 16, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_05a_od9_47 :
    m7a_05a_odBoxOk 9
      ⟨405, 421, 16, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_05a_od9_48 :
    m7a_05a_odBoxOk 9
      ⟨421, 437, 16, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_05a_od9_49 :
    m7a_05a_odBoxOk 9
      ⟨437, 453, 16, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_05a_od9_50 :
    m7a_05a_odBoxOk 9
      ⟨453, 469, 16, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_05a_od9_51 :
    m7a_05a_odBoxOk 9
      ⟨469, 485, 16, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_05a_od9_52 :
    m7a_05a_odBoxOk 9
      ⟨485, 501, 16, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_05a_od9_53 :
    m7a_05a_odBoxOk 9
      ⟨501, 517, 16, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_05a_od9_54 :
    m7a_05a_odBoxOk 9
      ⟨517, 549, 16, 16, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_05a_od9_55 :
    m7a_05a_odBoxOk 9
      ⟨549, 581, 16, 14, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_05a_od9_56 :
    m7a_05a_odBoxOk 9
      ⟨581, 613, 16, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_05a_od9_57 :
    m7a_05a_odBoxOk 9
      ⟨613, 645, 16, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_05a_od9_58 :
    m7a_05a_odBoxOk 9
      ⟨645, 677, 16, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_05a_od9_59 :
    m7a_05a_odBoxOk 9
      ⟨677, 709, 16, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_05a_od9_60 :
    m7a_05a_odBoxOk 9
      ⟨1418, 1477, 32, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_05a_od9_61 :
    m7a_05a_odBoxOk 9
      ⟨1477, 1536, 32, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m7a_05a_od9_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7a_05a_pPos m7a_05a_pNeg m7a_05a_pPosCol m7a_05a_pNegCol
      1024 1027 2450 2455 2000 9
      48 1 10 1 m7a_05a_od9_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_05a_od9_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_05a_od9_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_05a_od9_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_05a_od9_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_05a_od9_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_05a_od9_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_05a_od9_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_05a_od9_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_05a_od9_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_05a_od9_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_05a_od9_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_05a_od9_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_05a_od9_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_05a_od9_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_05a_od9_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_05a_od9_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_05a_od9_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_05a_od9_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_05a_od9_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_05a_od9_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_05a_od9_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_05a_od9_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_05a_od9_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_05a_od9_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_05a_od9_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_05a_od9_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_05a_od9_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_05a_od9_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_05a_od9_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_05a_od9_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_05a_od9_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_05a_od9_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_05a_od9_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_05a_od9_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_05a_od9_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_05a_od9_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_05a_od9_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_05a_od9_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_05a_od9_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_05a_od9_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_05a_od9_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_05a_od9_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_05a_od9_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_05a_od9_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_05a_od9_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_05a_od9_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_05a_od9_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_05a_od9_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_05a_od9_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_05a_od9_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_05a_od9_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_05a_od9_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_05a_od9_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_05a_od9_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_05a_od9_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_05a_od9_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_05a_od9_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_05a_od9_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_05a_od9_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_05a_od9_59 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_05a_od9_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_05a_od9_61 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
