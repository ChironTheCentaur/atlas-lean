/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9ABA02aCore

/-!
# Mixed Odd Chunk 10 for `[0.515,0.5155]x[1.375625,1.377188]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [10..10]` for `m9aba_02a` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9aba_02a_od10_0 :
    m9aba_02a_odBoxOk 10
      ⟨88, 89, 8, 37, 7, 1, true⟩ = true := by
  decide +kernel
private theorem m9aba_02a_od10_1 :
    m9aba_02a_odBoxOk 10
      ⟨89, 90, 8, 37, 7, 1, true⟩ = true := by
  decide +kernel
private theorem m9aba_02a_od10_2 :
    m9aba_02a_odBoxOk 10
      ⟨90, 91, 8, 37, 7, 1, true⟩ = true := by
  decide +kernel
private theorem m9aba_02a_od10_3 :
    m9aba_02a_odBoxOk 10
      ⟨91, 92, 8, 37, 7, 1, true⟩ = true := by
  decide +kernel
private theorem m9aba_02a_od10_4 :
    m9aba_02a_odBoxOk 10
      ⟨92, 93, 8, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02a_od10_5 :
    m9aba_02a_odBoxOk 10
      ⟨93, 94, 8, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02a_od10_6 :
    m9aba_02a_odBoxOk 10
      ⟨94, 95, 8, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02a_od10_7 :
    m9aba_02a_odBoxOk 10
      ⟨95, 96, 8, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02a_od10_8 :
    m9aba_02a_odBoxOk 10
      ⟨96, 97, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02a_od10_9 :
    m9aba_02a_odBoxOk 10
      ⟨97, 98, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02a_od10_10 :
    m9aba_02a_odBoxOk 10
      ⟨98, 99, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02a_od10_11 :
    m9aba_02a_odBoxOk 10
      ⟨99, 100, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02a_od10_12 :
    m9aba_02a_odBoxOk 10
      ⟨100, 101, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02a_od10_13 :
    m9aba_02a_odBoxOk 10
      ⟨101, 102, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02a_od10_14 :
    m9aba_02a_odBoxOk 10
      ⟨102, 103, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02a_od10_15 :
    m9aba_02a_odBoxOk 10
      ⟨103, 104, 8, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02a_od10_16 :
    m9aba_02a_odBoxOk 10
      ⟨104, 105, 8, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02a_od10_17 :
    m9aba_02a_odBoxOk 10
      ⟨105, 106, 8, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02a_od10_18 :
    m9aba_02a_odBoxOk 10
      ⟨106, 107, 8, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02a_od10_19 :
    m9aba_02a_odBoxOk 10
      ⟨107, 109, 8, 35, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02a_od10_20 :
    m9aba_02a_odBoxOk 10
      ⟨109, 111, 8, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02a_od10_21 :
    m9aba_02a_odBoxOk 10
      ⟨111, 113, 8, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02a_od10_22 :
    m9aba_02a_odBoxOk 10
      ⟨113, 115, 8, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02a_od10_23 :
    m9aba_02a_odBoxOk 10
      ⟨115, 117, 8, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02a_od10_24 :
    m9aba_02a_odBoxOk 10
      ⟨117, 119, 8, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02a_od10_25 :
    m9aba_02a_odBoxOk 10
      ⟨119, 121, 8, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02a_od10_26 :
    m9aba_02a_odBoxOk 10
      ⟨121, 123, 8, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02a_od10_27 :
    m9aba_02a_odBoxOk 10
      ⟨123, 125, 8, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02a_od10_28 :
    m9aba_02a_odBoxOk 10
      ⟨125, 127, 8, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02a_od10_29 :
    m9aba_02a_odBoxOk 10
      ⟨127, 129, 8, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02a_od10_30 :
    m9aba_02a_odBoxOk 10
      ⟨129, 131, 8, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02a_od10_31 :
    m9aba_02a_odBoxOk 10
      ⟨131, 133, 8, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02a_od10_32 :
    m9aba_02a_odBoxOk 10
      ⟨133, 135, 8, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02a_od10_33 :
    m9aba_02a_odBoxOk 10
      ⟨135, 139, 8, 32, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02a_od10_34 :
    m9aba_02a_odBoxOk 10
      ⟨139, 143, 8, 31, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02a_od10_35 :
    m9aba_02a_odBoxOk 10
      ⟨143, 147, 8, 31, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02a_od10_36 :
    m9aba_02a_odBoxOk 10
      ⟨147, 151, 8, 30, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02a_od10_37 :
    m9aba_02a_odBoxOk 10
      ⟨151, 155, 8, 30, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02a_od10_38 :
    m9aba_02a_odBoxOk 10
      ⟨155, 159, 8, 29, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_02a_od10_39 :
    m9aba_02a_odBoxOk 10
      ⟨159, 163, 8, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_02a_od10_40 :
    m9aba_02a_odBoxOk 10
      ⟨163, 167, 8, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_02a_od10_41 :
    m9aba_02a_odBoxOk 10
      ⟨167, 171, 8, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_02a_od10_42 :
    m9aba_02a_odBoxOk 10
      ⟨171, 175, 8, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_02a_od10_43 :
    m9aba_02a_odBoxOk 10
      ⟨175, 179, 8, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_02a_od10_44 :
    m9aba_02a_odBoxOk 10
      ⟨179, 183, 8, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_02a_od10_45 :
    m9aba_02a_odBoxOk 10
      ⟨183, 187, 8, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_02a_od10_46 :
    m9aba_02a_odBoxOk 10
      ⟨187, 191, 8, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_02a_od10_47 :
    m9aba_02a_odBoxOk 10
      ⟨191, 195, 8, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_02a_od10_48 :
    m9aba_02a_odBoxOk 10
      ⟨195, 199, 8, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_02a_od10_49 :
    m9aba_02a_odBoxOk 10
      ⟨199, 203, 8, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_02a_od10_50 :
    m9aba_02a_odBoxOk 10
      ⟨203, 211, 8, 23, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02a_od10_51 :
    m9aba_02a_odBoxOk 10
      ⟨211, 219, 8, 22, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_02a_od10_52 :
    m9aba_02a_odBoxOk 10
      ⟨219, 227, 8, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_02a_od10_53 :
    m9aba_02a_odBoxOk 10
      ⟨227, 235, 8, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_02a_od10_54 :
    m9aba_02a_odBoxOk 10
      ⟨235, 243, 8, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_02a_od10_55 :
    m9aba_02a_odBoxOk 10
      ⟨243, 251, 8, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_02a_od10_56 :
    m9aba_02a_odBoxOk 10
      ⟨251, 259, 8, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_02a_od10_57 :
    m9aba_02a_odBoxOk 10
      ⟨259, 267, 8, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_02a_od10_58 :
    m9aba_02a_odBoxOk 10
      ⟨267, 275, 8, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_02a_od10_59 :
    m9aba_02a_odBoxOk 10
      ⟨275, 283, 8, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_02a_od10_60 :
    m9aba_02a_odBoxOk 10
      ⟨283, 291, 8, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_02a_od10_61 :
    m9aba_02a_odBoxOk 10
      ⟨291, 299, 8, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_02a_od10_62 :
    m9aba_02a_odBoxOk 10
      ⟨299, 307, 8, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_02a_od10_63 :
    m9aba_02a_odBoxOk 10
      ⟨307, 315, 8, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_02a_od10_64 :
    m9aba_02a_odBoxOk 10
      ⟨315, 323, 8, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_02a_od10_65 :
    m9aba_02a_odBoxOk 10
      ⟨323, 331, 8, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_02a_od10_66 :
    m9aba_02a_odBoxOk 10
      ⟨331, 347, 8, 7, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_02a_od10_67 :
    m9aba_02a_odBoxOk 10
      ⟨347, 363, 8, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_02a_od10_68 :
    m9aba_02a_odBoxOk 10
      ⟨726, 747, 16, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_02a_od10_69 :
    m9aba_02a_odBoxOk 10
      ⟨747, 768, 16, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m9aba_02a_od10_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9aba_02a_pPos m9aba_02a_pNeg m9aba_02a_pPosCol m9aba_02a_pNegCol
      8240 8248 22010 22035 16000 10
      48 1 11 1 m9aba_02a_od10_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02a_od10_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02a_od10_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02a_od10_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02a_od10_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02a_od10_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02a_od10_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02a_od10_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02a_od10_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02a_od10_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02a_od10_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02a_od10_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02a_od10_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02a_od10_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02a_od10_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02a_od10_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02a_od10_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02a_od10_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02a_od10_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02a_od10_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02a_od10_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02a_od10_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02a_od10_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02a_od10_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02a_od10_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02a_od10_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02a_od10_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02a_od10_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02a_od10_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02a_od10_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02a_od10_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02a_od10_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02a_od10_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02a_od10_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02a_od10_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02a_od10_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02a_od10_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02a_od10_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02a_od10_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02a_od10_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02a_od10_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02a_od10_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02a_od10_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02a_od10_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02a_od10_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02a_od10_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02a_od10_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02a_od10_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02a_od10_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02a_od10_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02a_od10_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02a_od10_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02a_od10_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02a_od10_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02a_od10_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02a_od10_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02a_od10_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02a_od10_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02a_od10_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02a_od10_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02a_od10_59 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02a_od10_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02a_od10_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02a_od10_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02a_od10_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02a_od10_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02a_od10_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02a_od10_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02a_od10_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02a_od10_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02a_od10_69 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
