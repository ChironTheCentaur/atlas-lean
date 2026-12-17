/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM8A15bbabaCore

/-!
# Mixed Odd Chunk 8 for `[0.515,0.51525]x[1.279375,1.28]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [8..9]` for `m8a_15bbaba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m8a_15bbaba_od8_0 :
    m8a_15bbaba_odBoxOk 8
      ⟨72, 73, 8, 39, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od8_1 :
    m8a_15bbaba_odBoxOk 8
      ⟨73, 74, 8, 39, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od8_2 :
    m8a_15bbaba_odBoxOk 8
      ⟨74, 75, 8, 39, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od8_3 :
    m8a_15bbaba_odBoxOk 8
      ⟨75, 76, 8, 39, 12, 4, true⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od8_4 :
    m8a_15bbaba_odBoxOk 8
      ⟨152, 153, 16, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od8_5 :
    m8a_15bbaba_odBoxOk 8
      ⟨153, 154, 16, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od8_6 :
    m8a_15bbaba_odBoxOk 8
      ⟨154, 155, 16, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od8_7 :
    m8a_15bbaba_odBoxOk 8
      ⟨155, 156, 16, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od8_8 :
    m8a_15bbaba_odBoxOk 8
      ⟨156, 157, 16, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od8_9 :
    m8a_15bbaba_odBoxOk 8
      ⟨157, 158, 16, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od8_10 :
    m8a_15bbaba_odBoxOk 8
      ⟨158, 159, 16, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od8_11 :
    m8a_15bbaba_odBoxOk 8
      ⟨159, 160, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od8_12 :
    m8a_15bbaba_odBoxOk 8
      ⟨160, 161, 16, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od8_13 :
    m8a_15bbaba_odBoxOk 8
      ⟨161, 163, 16, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od8_14 :
    m8a_15bbaba_odBoxOk 8
      ⟨163, 165, 16, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od8_15 :
    m8a_15bbaba_odBoxOk 8
      ⟨165, 167, 16, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od8_16 :
    m8a_15bbaba_odBoxOk 8
      ⟨167, 169, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od8_17 :
    m8a_15bbaba_odBoxOk 8
      ⟨169, 171, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od8_18 :
    m8a_15bbaba_odBoxOk 8
      ⟨171, 173, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od8_19 :
    m8a_15bbaba_odBoxOk 8
      ⟨173, 177, 16, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od8_20 :
    m8a_15bbaba_odBoxOk 8
      ⟨177, 181, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od8_21 :
    m8a_15bbaba_odBoxOk 8
      ⟨181, 185, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od8_22 :
    m8a_15bbaba_odBoxOk 8
      ⟨185, 189, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od8_23 :
    m8a_15bbaba_odBoxOk 8
      ⟨189, 193, 16, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od8_24 :
    m8a_15bbaba_odBoxOk 8
      ⟨193, 197, 16, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od8_25 :
    m8a_15bbaba_odBoxOk 8
      ⟨197, 205, 16, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od8_26 :
    m8a_15bbaba_odBoxOk 8
      ⟨205, 213, 16, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od8_27 :
    m8a_15bbaba_odBoxOk 8
      ⟨213, 221, 16, 35, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od8_28 :
    m8a_15bbaba_odBoxOk 8
      ⟨221, 229, 16, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od8_29 :
    m8a_15bbaba_odBoxOk 8
      ⟨229, 237, 16, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od8_30 :
    m8a_15bbaba_odBoxOk 8
      ⟨237, 245, 16, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od8_31 :
    m8a_15bbaba_odBoxOk 8
      ⟨245, 253, 16, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od8_32 :
    m8a_15bbaba_odBoxOk 8
      ⟨253, 269, 16, 33, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od8_33 :
    m8a_15bbaba_odBoxOk 8
      ⟨269, 285, 16, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od8_34 :
    m8a_15bbaba_odBoxOk 8
      ⟨285, 301, 16, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od8_35 :
    m8a_15bbaba_odBoxOk 8
      ⟨301, 317, 16, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od8_36 :
    m8a_15bbaba_odBoxOk 8
      ⟨317, 333, 16, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od8_37 :
    m8a_15bbaba_odBoxOk 8
      ⟨333, 349, 16, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od8_38 :
    m8a_15bbaba_odBoxOk 8
      ⟨349, 381, 16, 27, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od8_39 :
    m8a_15bbaba_odBoxOk 8
      ⟨381, 413, 16, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od8_40 :
    m8a_15bbaba_odBoxOk 8
      ⟨413, 445, 16, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od8_41 :
    m8a_15bbaba_odBoxOk 8
      ⟨445, 477, 16, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od8_42 :
    m8a_15bbaba_odBoxOk 8
      ⟨477, 509, 16, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od8_43 :
    m8a_15bbaba_odBoxOk 8
      ⟨509, 541, 16, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od8_44 :
    m8a_15bbaba_odBoxOk 8
      ⟨541, 573, 16, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od8_45 :
    m8a_15bbaba_odBoxOk 8
      ⟨573, 637, 16, 13, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od8_46 :
    m8a_15bbaba_odBoxOk 8
      ⟨637, 701, 16, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od8_47 :
    m8a_15bbaba_odBoxOk 8
      ⟨701, 765, 16, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od8_48 :
    m8a_15bbaba_odBoxOk 8
      ⟨765, 768, 16, 1, 1, 0, false⟩ = true := by
  decide +kernel
theorem m8a_15bbaba_od8_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8a_15bbaba_pPos m8a_15bbaba_pNeg m8a_15bbaba_pPosCol m8a_15bbaba_pNegCol
      4120 4122 10235 10240 8000 8
      48 1 9 1 m8a_15bbaba_od8_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od8_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od8_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od8_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od8_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od8_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od8_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od8_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od8_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od8_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od8_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od8_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od8_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od8_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od8_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od8_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od8_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od8_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od8_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od8_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od8_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od8_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od8_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od8_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od8_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od8_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od8_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od8_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od8_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od8_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od8_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od8_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od8_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od8_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od8_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od8_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od8_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od8_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od8_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od8_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od8_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od8_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od8_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od8_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od8_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od8_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od8_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od8_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od8_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od8_48 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m8a_15bbaba_od9_0 :
    m8a_15bbaba_odBoxOk 9
      ⟨80, 81, 8, 38, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od9_1 :
    m8a_15bbaba_odBoxOk 9
      ⟨162, 163, 16, 38, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od9_2 :
    m8a_15bbaba_odBoxOk 9
      ⟨163, 164, 16, 38, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od9_3 :
    m8a_15bbaba_odBoxOk 9
      ⟨164, 165, 16, 38, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od9_4 :
    m8a_15bbaba_odBoxOk 9
      ⟨165, 166, 16, 38, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od9_5 :
    m8a_15bbaba_odBoxOk 9
      ⟨166, 167, 16, 38, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od9_6 :
    m8a_15bbaba_odBoxOk 9
      ⟨167, 168, 16, 38, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od9_7 :
    m8a_15bbaba_odBoxOk 9
      ⟨168, 169, 16, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od9_8 :
    m8a_15bbaba_odBoxOk 9
      ⟨169, 170, 16, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od9_9 :
    m8a_15bbaba_odBoxOk 9
      ⟨170, 171, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od9_10 :
    m8a_15bbaba_odBoxOk 9
      ⟨171, 172, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od9_11 :
    m8a_15bbaba_odBoxOk 9
      ⟨86, 87, 8, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od9_12 :
    m8a_15bbaba_odBoxOk 9
      ⟨87, 88, 8, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od9_13 :
    m8a_15bbaba_odBoxOk 9
      ⟨88, 89, 8, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od9_14 :
    m8a_15bbaba_odBoxOk 9
      ⟨89, 90, 8, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od9_15 :
    m8a_15bbaba_odBoxOk 9
      ⟨90, 91, 8, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od9_16 :
    m8a_15bbaba_odBoxOk 9
      ⟨91, 92, 8, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od9_17 :
    m8a_15bbaba_odBoxOk 9
      ⟨92, 93, 8, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od9_18 :
    m8a_15bbaba_odBoxOk 9
      ⟨93, 94, 8, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od9_19 :
    m8a_15bbaba_odBoxOk 9
      ⟨94, 95, 8, 37, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od9_20 :
    m8a_15bbaba_odBoxOk 9
      ⟨95, 97, 8, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od9_21 :
    m8a_15bbaba_odBoxOk 9
      ⟨97, 99, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od9_22 :
    m8a_15bbaba_odBoxOk 9
      ⟨99, 101, 8, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od9_23 :
    m8a_15bbaba_odBoxOk 9
      ⟨101, 103, 8, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od9_24 :
    m8a_15bbaba_odBoxOk 9
      ⟨103, 105, 8, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od9_25 :
    m8a_15bbaba_odBoxOk 9
      ⟨105, 107, 8, 35, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od9_26 :
    m8a_15bbaba_odBoxOk 9
      ⟨107, 109, 8, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od9_27 :
    m8a_15bbaba_odBoxOk 9
      ⟨109, 111, 8, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od9_28 :
    m8a_15bbaba_odBoxOk 9
      ⟨111, 113, 8, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od9_29 :
    m8a_15bbaba_odBoxOk 9
      ⟨113, 115, 8, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od9_30 :
    m8a_15bbaba_odBoxOk 9
      ⟨115, 117, 8, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od9_31 :
    m8a_15bbaba_odBoxOk 9
      ⟨117, 119, 8, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od9_32 :
    m8a_15bbaba_odBoxOk 9
      ⟨119, 123, 8, 34, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od9_33 :
    m8a_15bbaba_odBoxOk 9
      ⟨123, 127, 8, 33, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od9_34 :
    m8a_15bbaba_odBoxOk 9
      ⟨127, 131, 8, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od9_35 :
    m8a_15bbaba_odBoxOk 9
      ⟨131, 135, 8, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od9_36 :
    m8a_15bbaba_odBoxOk 9
      ⟨135, 139, 8, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od9_37 :
    m8a_15bbaba_odBoxOk 9
      ⟨139, 143, 8, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od9_38 :
    m8a_15bbaba_odBoxOk 9
      ⟨143, 147, 8, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od9_39 :
    m8a_15bbaba_odBoxOk 9
      ⟨147, 151, 8, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od9_40 :
    m8a_15bbaba_odBoxOk 9
      ⟨151, 155, 8, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od9_41 :
    m8a_15bbaba_odBoxOk 9
      ⟨155, 159, 8, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od9_42 :
    m8a_15bbaba_odBoxOk 9
      ⟨159, 163, 8, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od9_43 :
    m8a_15bbaba_odBoxOk 9
      ⟨163, 167, 8, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od9_44 :
    m8a_15bbaba_odBoxOk 9
      ⟨167, 171, 8, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od9_45 :
    m8a_15bbaba_odBoxOk 9
      ⟨171, 175, 8, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od9_46 :
    m8a_15bbaba_odBoxOk 9
      ⟨175, 183, 8, 27, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od9_47 :
    m8a_15bbaba_odBoxOk 9
      ⟨183, 191, 8, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od9_48 :
    m8a_15bbaba_odBoxOk 9
      ⟨191, 199, 8, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od9_49 :
    m8a_15bbaba_odBoxOk 9
      ⟨199, 207, 8, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od9_50 :
    m8a_15bbaba_odBoxOk 9
      ⟨207, 215, 8, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od9_51 :
    m8a_15bbaba_odBoxOk 9
      ⟨215, 223, 8, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od9_52 :
    m8a_15bbaba_odBoxOk 9
      ⟨223, 231, 8, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od9_53 :
    m8a_15bbaba_odBoxOk 9
      ⟨231, 239, 8, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od9_54 :
    m8a_15bbaba_odBoxOk 9
      ⟨239, 247, 8, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od9_55 :
    m8a_15bbaba_odBoxOk 9
      ⟨247, 255, 8, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od9_56 :
    m8a_15bbaba_odBoxOk 9
      ⟨255, 263, 8, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od9_57 :
    m8a_15bbaba_odBoxOk 9
      ⟨263, 271, 8, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od9_58 :
    m8a_15bbaba_odBoxOk 9
      ⟨271, 279, 8, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od9_59 :
    m8a_15bbaba_odBoxOk 9
      ⟨279, 287, 8, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od9_60 :
    m8a_15bbaba_odBoxOk 9
      ⟨287, 303, 8, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od9_61 :
    m8a_15bbaba_odBoxOk 9
      ⟨303, 319, 8, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od9_62 :
    m8a_15bbaba_odBoxOk 9
      ⟨319, 335, 8, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od9_63 :
    m8a_15bbaba_odBoxOk 9
      ⟨335, 351, 8, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od9_64 :
    m8a_15bbaba_odBoxOk 9
      ⟨351, 367, 8, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od9_65 :
    m8a_15bbaba_odBoxOk 9
      ⟨367, 384, 8, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem m8a_15bbaba_od9_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8a_15bbaba_pPos m8a_15bbaba_pNeg m8a_15bbaba_pPosCol m8a_15bbaba_pNegCol
      4120 4122 10235 10240 8000 9
      48 1 10 1 m8a_15bbaba_od9_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od9_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od9_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od9_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od9_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od9_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od9_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od9_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od9_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od9_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od9_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od9_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od9_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od9_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od9_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od9_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od9_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od9_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od9_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od9_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od9_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od9_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od9_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od9_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od9_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od9_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od9_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od9_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od9_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od9_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od9_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od9_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od9_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od9_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od9_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od9_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od9_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od9_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od9_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od9_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od9_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od9_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od9_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od9_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od9_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od9_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od9_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od9_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od9_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od9_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od9_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od9_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od9_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od9_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od9_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od9_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od9_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od9_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od9_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od9_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od9_59 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od9_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od9_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od9_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od9_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od9_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od9_65 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
