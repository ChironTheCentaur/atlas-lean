/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7BbLo09abbCore

/-!
# Mixed Odd Chunk 9 for `[0.51425,0.515]x[1.347187,1.348125]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [9..9]` for `m7bblo_09abb` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m7bblo_09abb_od9_0 :
    m7bblo_09abb_odBoxOk 9
      ⟨160, 161, 16, 38, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m7bblo_09abb_od9_1 :
    m7bblo_09abb_odBoxOk 9
      ⟨161, 162, 16, 38, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m7bblo_09abb_od9_2 :
    m7bblo_09abb_odBoxOk 9
      ⟨162, 163, 16, 38, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7bblo_09abb_od9_3 :
    m7bblo_09abb_odBoxOk 9
      ⟨326, 327, 32, 38, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m7bblo_09abb_od9_4 :
    m7bblo_09abb_odBoxOk 9
      ⟨327, 328, 32, 38, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m7bblo_09abb_od9_5 :
    m7bblo_09abb_odBoxOk 9
      ⟨328, 329, 32, 38, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m7bblo_09abb_od9_6 :
    m7bblo_09abb_odBoxOk 9
      ⟨329, 330, 32, 38, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m7bblo_09abb_od9_7 :
    m7bblo_09abb_odBoxOk 9
      ⟨330, 331, 32, 38, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m7bblo_09abb_od9_8 :
    m7bblo_09abb_odBoxOk 9
      ⟨331, 332, 32, 38, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m7bblo_09abb_od9_9 :
    m7bblo_09abb_odBoxOk 9
      ⟨332, 333, 32, 38, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m7bblo_09abb_od9_10 :
    m7bblo_09abb_odBoxOk 9
      ⟨333, 334, 32, 38, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m7bblo_09abb_od9_11 :
    m7bblo_09abb_odBoxOk 9
      ⟨334, 335, 32, 38, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m7bblo_09abb_od9_12 :
    m7bblo_09abb_odBoxOk 9
      ⟨335, 336, 32, 38, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m7bblo_09abb_od9_13 :
    m7bblo_09abb_odBoxOk 9
      ⟨336, 337, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09abb_od9_14 :
    m7bblo_09abb_odBoxOk 9
      ⟨337, 338, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09abb_od9_15 :
    m7bblo_09abb_odBoxOk 9
      ⟨338, 339, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09abb_od9_16 :
    m7bblo_09abb_odBoxOk 9
      ⟨339, 341, 32, 38, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09abb_od9_17 :
    m7bblo_09abb_odBoxOk 9
      ⟨341, 343, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09abb_od9_18 :
    m7bblo_09abb_odBoxOk 9
      ⟨343, 345, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09abb_od9_19 :
    m7bblo_09abb_odBoxOk 9
      ⟨345, 347, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09abb_od9_20 :
    m7bblo_09abb_odBoxOk 9
      ⟨347, 349, 32, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09abb_od9_21 :
    m7bblo_09abb_odBoxOk 9
      ⟨349, 351, 32, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09abb_od9_22 :
    m7bblo_09abb_odBoxOk 9
      ⟨351, 355, 32, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09abb_od9_23 :
    m7bblo_09abb_odBoxOk 9
      ⟨355, 359, 32, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09abb_od9_24 :
    m7bblo_09abb_odBoxOk 9
      ⟨359, 363, 32, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09abb_od9_25 :
    m7bblo_09abb_odBoxOk 9
      ⟨363, 367, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09abb_od9_26 :
    m7bblo_09abb_odBoxOk 9
      ⟨367, 371, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09abb_od9_27 :
    m7bblo_09abb_odBoxOk 9
      ⟨371, 375, 32, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09abb_od9_28 :
    m7bblo_09abb_odBoxOk 9
      ⟨375, 383, 32, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09abb_od9_29 :
    m7bblo_09abb_odBoxOk 9
      ⟨383, 391, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09abb_od9_30 :
    m7bblo_09abb_odBoxOk 9
      ⟨391, 399, 32, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09abb_od9_31 :
    m7bblo_09abb_odBoxOk 9
      ⟨399, 407, 32, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09abb_od9_32 :
    m7bblo_09abb_odBoxOk 9
      ⟨407, 415, 32, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09abb_od9_33 :
    m7bblo_09abb_odBoxOk 9
      ⟨415, 423, 32, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09abb_od9_34 :
    m7bblo_09abb_odBoxOk 9
      ⟨423, 439, 32, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09abb_od9_35 :
    m7bblo_09abb_odBoxOk 9
      ⟨439, 455, 32, 35, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09abb_od9_36 :
    m7bblo_09abb_odBoxOk 9
      ⟨455, 471, 32, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09abb_od9_37 :
    m7bblo_09abb_odBoxOk 9
      ⟨471, 487, 32, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09abb_od9_38 :
    m7bblo_09abb_odBoxOk 9
      ⟨487, 503, 32, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09abb_od9_39 :
    m7bblo_09abb_odBoxOk 9
      ⟨503, 519, 32, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09abb_od9_40 :
    m7bblo_09abb_odBoxOk 9
      ⟨519, 551, 32, 32, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09abb_od9_41 :
    m7bblo_09abb_odBoxOk 9
      ⟨551, 583, 32, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09abb_od9_42 :
    m7bblo_09abb_odBoxOk 9
      ⟨583, 615, 32, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09abb_od9_43 :
    m7bblo_09abb_odBoxOk 9
      ⟨615, 647, 32, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09abb_od9_44 :
    m7bblo_09abb_odBoxOk 9
      ⟨647, 679, 32, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09abb_od9_45 :
    m7bblo_09abb_odBoxOk 9
      ⟨679, 711, 32, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09abb_od9_46 :
    m7bblo_09abb_odBoxOk 9
      ⟨711, 743, 32, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09abb_od9_47 :
    m7bblo_09abb_odBoxOk 9
      ⟨743, 807, 32, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09abb_od9_48 :
    m7bblo_09abb_odBoxOk 9
      ⟨807, 871, 32, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09abb_od9_49 :
    m7bblo_09abb_odBoxOk 9
      ⟨871, 935, 32, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09abb_od9_50 :
    m7bblo_09abb_odBoxOk 9
      ⟨935, 999, 32, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09abb_od9_51 :
    m7bblo_09abb_odBoxOk 9
      ⟨999, 1063, 32, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09abb_od9_52 :
    m7bblo_09abb_odBoxOk 9
      ⟨1063, 1127, 32, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09abb_od9_53 :
    m7bblo_09abb_odBoxOk 9
      ⟨1127, 1191, 32, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09abb_od9_54 :
    m7bblo_09abb_odBoxOk 9
      ⟨1191, 1319, 32, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09abb_od9_55 :
    m7bblo_09abb_odBoxOk 9
      ⟨1319, 1447, 32, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09abb_od9_56 :
    m7bblo_09abb_odBoxOk 9
      ⟨1447, 1536, 32, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem m7bblo_09abb_od9_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bblo_09abb_pPos m7bblo_09abb_pNeg m7bblo_09abb_pPosCol m7bblo_09abb_pNegCol
      8228 8240 21555 21570 16000 9
      48 1 10 1 m7bblo_09abb_od9_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09abb_od9_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09abb_od9_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09abb_od9_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09abb_od9_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09abb_od9_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09abb_od9_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09abb_od9_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09abb_od9_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09abb_od9_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09abb_od9_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09abb_od9_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09abb_od9_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09abb_od9_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09abb_od9_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09abb_od9_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09abb_od9_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09abb_od9_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09abb_od9_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09abb_od9_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09abb_od9_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09abb_od9_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09abb_od9_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09abb_od9_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09abb_od9_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09abb_od9_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09abb_od9_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09abb_od9_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09abb_od9_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09abb_od9_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09abb_od9_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09abb_od9_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09abb_od9_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09abb_od9_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09abb_od9_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09abb_od9_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09abb_od9_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09abb_od9_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09abb_od9_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09abb_od9_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09abb_od9_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09abb_od9_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09abb_od9_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09abb_od9_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09abb_od9_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09abb_od9_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09abb_od9_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09abb_od9_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09abb_od9_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09abb_od9_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09abb_od9_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09abb_od9_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09abb_od9_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09abb_od9_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09abb_od9_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09abb_od9_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09abb_od9_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09abb_od9_56 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
