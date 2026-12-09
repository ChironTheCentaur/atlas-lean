/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7BbLo06abaCore

/-!
# Mixed Odd Chunk 7 for `[0.51425,0.515]x[1.335,1.335938]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [7..7]` for `m7bblo_06aba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m7bblo_06aba_od7_0 :
    m7bblo_06aba_odBoxOk 7
      ⟨64, 65, 8, 40, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od7_1 :
    m7bblo_06aba_odBoxOk 7
      ⟨130, 131, 16, 40, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od7_2 :
    m7bblo_06aba_odBoxOk 7
      ⟨131, 132, 16, 40, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od7_3 :
    m7bblo_06aba_odBoxOk 7
      ⟨132, 133, 16, 40, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od7_4 :
    m7bblo_06aba_odBoxOk 7
      ⟨133, 134, 16, 40, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od7_5 :
    m7bblo_06aba_odBoxOk 7
      ⟨134, 135, 16, 40, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od7_6 :
    m7bblo_06aba_odBoxOk 7
      ⟨135, 136, 16, 40, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od7_7 :
    m7bblo_06aba_odBoxOk 7
      ⟨272, 273, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od7_8 :
    m7bblo_06aba_odBoxOk 7
      ⟨273, 274, 32, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od7_9 :
    m7bblo_06aba_odBoxOk 7
      ⟨274, 275, 32, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od7_10 :
    m7bblo_06aba_odBoxOk 7
      ⟨275, 276, 32, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od7_11 :
    m7bblo_06aba_odBoxOk 7
      ⟨276, 277, 32, 40, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od7_12 :
    m7bblo_06aba_odBoxOk 7
      ⟨554, 555, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od7_13 :
    m7bblo_06aba_odBoxOk 7
      ⟨555, 556, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od7_14 :
    m7bblo_06aba_odBoxOk 7
      ⟨556, 557, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od7_15 :
    m7bblo_06aba_odBoxOk 7
      ⟨557, 558, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od7_16 :
    m7bblo_06aba_odBoxOk 7
      ⟨558, 559, 64, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od7_17 :
    m7bblo_06aba_odBoxOk 7
      ⟨559, 560, 64, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od7_18 :
    m7bblo_06aba_odBoxOk 7
      ⟨560, 561, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od7_19 :
    m7bblo_06aba_odBoxOk 7
      ⟨561, 562, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od7_20 :
    m7bblo_06aba_odBoxOk 7
      ⟨562, 563, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od7_21 :
    m7bblo_06aba_odBoxOk 7
      ⟨563, 565, 64, 40, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od7_22 :
    m7bblo_06aba_odBoxOk 7
      ⟨565, 567, 64, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od7_23 :
    m7bblo_06aba_odBoxOk 7
      ⟨567, 569, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od7_24 :
    m7bblo_06aba_odBoxOk 7
      ⟨569, 571, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od7_25 :
    m7bblo_06aba_odBoxOk 7
      ⟨571, 573, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od7_26 :
    m7bblo_06aba_odBoxOk 7
      ⟨573, 575, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od7_27 :
    m7bblo_06aba_odBoxOk 7
      ⟨575, 579, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od7_28 :
    m7bblo_06aba_odBoxOk 7
      ⟨579, 583, 64, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od7_29 :
    m7bblo_06aba_odBoxOk 7
      ⟨583, 587, 64, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od7_30 :
    m7bblo_06aba_odBoxOk 7
      ⟨587, 591, 64, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od7_31 :
    m7bblo_06aba_odBoxOk 7
      ⟨591, 595, 64, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od7_32 :
    m7bblo_06aba_odBoxOk 7
      ⟨595, 603, 64, 39, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od7_33 :
    m7bblo_06aba_odBoxOk 7
      ⟨603, 611, 64, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od7_34 :
    m7bblo_06aba_odBoxOk 7
      ⟨611, 619, 64, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od7_35 :
    m7bblo_06aba_odBoxOk 7
      ⟨619, 627, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od7_36 :
    m7bblo_06aba_odBoxOk 7
      ⟨627, 635, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od7_37 :
    m7bblo_06aba_odBoxOk 7
      ⟨635, 643, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od7_38 :
    m7bblo_06aba_odBoxOk 7
      ⟨643, 659, 64, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od7_39 :
    m7bblo_06aba_odBoxOk 7
      ⟨659, 675, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od7_40 :
    m7bblo_06aba_odBoxOk 7
      ⟨675, 691, 64, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od7_41 :
    m7bblo_06aba_odBoxOk 7
      ⟨691, 707, 64, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od7_42 :
    m7bblo_06aba_odBoxOk 7
      ⟨707, 723, 64, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od7_43 :
    m7bblo_06aba_odBoxOk 7
      ⟨723, 739, 64, 37, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od7_44 :
    m7bblo_06aba_odBoxOk 7
      ⟨739, 771, 64, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od7_45 :
    m7bblo_06aba_odBoxOk 7
      ⟨771, 803, 64, 36, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od7_46 :
    m7bblo_06aba_odBoxOk 7
      ⟨803, 835, 64, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od7_47 :
    m7bblo_06aba_odBoxOk 7
      ⟨835, 867, 64, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od7_48 :
    m7bblo_06aba_odBoxOk 7
      ⟨867, 899, 64, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od7_49 :
    m7bblo_06aba_odBoxOk 7
      ⟨899, 931, 64, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od7_50 :
    m7bblo_06aba_odBoxOk 7
      ⟨931, 995, 64, 34, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od7_51 :
    m7bblo_06aba_odBoxOk 7
      ⟨995, 1059, 64, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od7_52 :
    m7bblo_06aba_odBoxOk 7
      ⟨1059, 1123, 64, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od7_53 :
    m7bblo_06aba_odBoxOk 7
      ⟨1123, 1187, 64, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od7_54 :
    m7bblo_06aba_odBoxOk 7
      ⟨1187, 1251, 64, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od7_55 :
    m7bblo_06aba_odBoxOk 7
      ⟨1251, 1315, 64, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od7_56 :
    m7bblo_06aba_odBoxOk 7
      ⟨1315, 1379, 64, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od7_57 :
    m7bblo_06aba_odBoxOk 7
      ⟨1379, 1507, 64, 27, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od7_58 :
    m7bblo_06aba_odBoxOk 7
      ⟨1507, 1635, 64, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od7_59 :
    m7bblo_06aba_odBoxOk 7
      ⟨1635, 1763, 64, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od7_60 :
    m7bblo_06aba_odBoxOk 7
      ⟨1763, 1891, 64, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od7_61 :
    m7bblo_06aba_odBoxOk 7
      ⟨1891, 2019, 64, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od7_62 :
    m7bblo_06aba_odBoxOk 7
      ⟨2019, 2147, 64, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od7_63 :
    m7bblo_06aba_odBoxOk 7
      ⟨2147, 2275, 64, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od7_64 :
    m7bblo_06aba_odBoxOk 7
      ⟨2275, 2531, 64, 13, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od7_65 :
    m7bblo_06aba_odBoxOk 7
      ⟨2531, 2787, 64, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od7_66 :
    m7bblo_06aba_odBoxOk 7
      ⟨2787, 3043, 64, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od7_67 :
    m7bblo_06aba_odBoxOk 7
      ⟨3043, 3072, 64, 1, 1, 0, false⟩ = true := by
  decide +kernel
theorem m7bblo_06aba_od7_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bblo_06aba_pPos m7bblo_06aba_pNeg m7bblo_06aba_pPosCol m7bblo_06aba_pNegCol
      8228 8240 21360 21375 16000 7
      48 1 8 1 m7bblo_06aba_od7_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od7_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od7_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od7_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od7_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od7_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od7_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od7_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od7_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od7_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od7_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od7_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od7_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od7_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od7_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od7_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od7_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od7_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od7_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od7_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od7_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od7_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od7_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od7_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od7_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od7_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od7_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od7_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od7_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od7_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od7_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od7_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od7_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od7_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od7_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od7_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od7_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od7_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od7_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od7_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od7_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od7_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od7_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od7_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od7_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od7_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od7_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od7_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od7_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od7_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od7_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od7_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od7_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od7_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od7_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od7_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od7_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od7_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od7_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od7_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od7_59 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od7_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od7_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od7_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od7_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od7_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od7_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od7_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od7_67 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
