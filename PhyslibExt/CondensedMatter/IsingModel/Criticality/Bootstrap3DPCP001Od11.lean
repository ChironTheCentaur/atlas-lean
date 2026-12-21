/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP001Core

/-!
# Parent Odd Continuum Chunk 11 for `[103/200,517/1000]x[32/25,129/100]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp001_od11_s0_0 :
    pcp001_odBoxOk 11
      ⟨96, 97, 8, 36, 7, 1, true⟩ = true := by
  decide +kernel
theorem pcp001_od11_s0_1 :
    pcp001_odBoxOk 11
      ⟨97, 98, 8, 36, 7, 1, true⟩ = true := by
  decide +kernel
theorem pcp001_od11_s0_2 :
    pcp001_odBoxOk 11
      ⟨98, 99, 8, 36, 7, 1, true⟩ = true := by
  decide +kernel
theorem pcp001_od11_s0_3 :
    pcp001_odBoxOk 11
      ⟨99, 100, 8, 36, 7, 1, true⟩ = true := by
  decide +kernel
theorem pcp001_od11_s0_4 :
    pcp001_odBoxOk 11
      ⟨100, 101, 8, 36, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od11_s0_5 :
    pcp001_odBoxOk 11
      ⟨101, 102, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od11_s0_6 :
    pcp001_odBoxOk 11
      ⟨102, 103, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od11_s0_7 :
    pcp001_odBoxOk 11
      ⟨103, 104, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od11_s0_8 :
    pcp001_odBoxOk 11
      ⟨104, 105, 8, 35, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od11_s0_9 :
    pcp001_odBoxOk 11
      ⟨105, 106, 8, 35, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od11_s0_10 :
    pcp001_odBoxOk 11
      ⟨106, 107, 8, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od11_s0_11 :
    pcp001_odBoxOk 11
      ⟨107, 108, 8, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od11_s0_12 :
    pcp001_odBoxOk 11
      ⟨108, 109, 8, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od11_s0_13 :
    pcp001_odBoxOk 11
      ⟨109, 111, 8, 35, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od11_s0_14 :
    pcp001_odBoxOk 11
      ⟨111, 113, 8, 35, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od11_s0_15 :
    pcp001_odBoxOk 11
      ⟨113, 115, 8, 34, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od11_s0_16 :
    pcp001_odBoxOk 11
      ⟨115, 117, 8, 34, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od11_s0_17 :
    pcp001_odBoxOk 11
      ⟨117, 119, 8, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od11_s0_18 :
    pcp001_odBoxOk 11
      ⟨119, 121, 8, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od11_s0_19 :
    pcp001_odBoxOk 11
      ⟨121, 123, 8, 33, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od11_s0_20 :
    pcp001_odBoxOk 11
      ⟨123, 125, 8, 33, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od11_s0_21 :
    pcp001_odBoxOk 11
      ⟨125, 127, 8, 33, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od11_s0_22 :
    pcp001_odBoxOk 11
      ⟨127, 129, 8, 33, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od11_s0_23 :
    pcp001_odBoxOk 11
      ⟨129, 133, 8, 32, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od11_s0_24 :
    pcp001_odBoxOk 11
      ⟨133, 137, 8, 32, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od11_s0_25 :
    pcp001_odBoxOk 11
      ⟨137, 141, 8, 31, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od11_s0_26 :
    pcp001_odBoxOk 11
      ⟨141, 145, 8, 31, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od11_s0_27 :
    pcp001_odBoxOk 11
      ⟨145, 149, 8, 30, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od11_s0_28 :
    pcp001_odBoxOk 11
      ⟨149, 153, 8, 30, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od11_s0_29 :
    pcp001_odBoxOk 11
      ⟨153, 157, 8, 29, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od11_s0_30 :
    pcp001_odBoxOk 11
      ⟨157, 161, 8, 29, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od11_s0_31 :
    pcp001_odBoxOk 11
      ⟨161, 165, 8, 28, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od11_s0_32 :
    pcp001_odBoxOk 11
      ⟨165, 169, 8, 28, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od11_s0_33 :
    pcp001_odBoxOk 11
      ⟨169, 177, 8, 27, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od11_s0_34 :
    pcp001_odBoxOk 11
      ⟨177, 185, 8, 26, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od11_s0_35 :
    pcp001_odBoxOk 11
      ⟨185, 193, 8, 25, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od11_s0_36 :
    pcp001_odBoxOk 11
      ⟨193, 201, 8, 24, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp001_od11_s0_37 :
    pcp001_odBoxOk 11
      ⟨201, 209, 8, 23, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp001_od11_s0_38 :
    pcp001_odBoxOk 11
      ⟨209, 217, 8, 22, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp001_od11_s0_39 :
    pcp001_odBoxOk 11
      ⟨217, 225, 8, 21, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp001_od11_s0_40 :
    pcp001_odBoxOk 11
      ⟨225, 233, 8, 20, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp001_od11_s0_41 :
    pcp001_odBoxOk 11
      ⟨233, 241, 8, 19, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp001_od11_s0_42 :
    pcp001_odBoxOk 11
      ⟨241, 249, 8, 18, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp001_od11_s0_43 :
    pcp001_odBoxOk 11
      ⟨249, 265, 8, 17, 9, 0, false⟩ = true := by
  decide +kernel
theorem pcp001_od11_s0_44 :
    pcp001_odBoxOk 11
      ⟨265, 281, 8, 15, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp001_od11_s0_45 :
    pcp001_odBoxOk 11
      ⟨281, 297, 8, 13, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp001_od11_s0_46 :
    pcp001_odBoxOk 11
      ⟨297, 313, 8, 11, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp001_od11_s0_47 :
    pcp001_odBoxOk 11
      ⟨313, 329, 8, 9, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp001_od11_s0_48 :
    pcp001_odBoxOk 11
      ⟨329, 345, 8, 7, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp001_od11_s0_49 :
    pcp001_odBoxOk 11
      ⟨345, 361, 8, 5, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp001_od11_s0_50 :
    pcp001_odBoxOk 11
      ⟨361, 384, 8, 3, 3, 0, false⟩ = true := by
  decide +kernel
def pcp001_od11_s0_boxes : List OddFastBox :=
  [⟨96, 97, 8, 36, 7, 1, true⟩, ⟨97, 98, 8, 36, 7, 1, true⟩, ⟨98, 99, 8, 36, 7, 1, true⟩,
   ⟨99, 100, 8, 36, 7, 1, true⟩, ⟨100, 101, 8, 36, 8, 1, false⟩, ⟨101, 102, 8, 36, 7, 1, false⟩,
   ⟨102, 103, 8, 36, 7, 1, false⟩, ⟨103, 104, 8, 36, 7, 1, false⟩, ⟨104, 105, 8, 35, 7, 1, false⟩,
   ⟨105, 106, 8, 35, 7, 1, false⟩, ⟨106, 107, 8, 35, 6, 1, false⟩, ⟨107, 108, 8, 35, 6, 1, false⟩,
   ⟨108, 109, 8, 35, 6, 1, false⟩, ⟨109, 111, 8, 35, 10, 1, false⟩,
   ⟨111, 113, 8, 35, 8, 1, false⟩, ⟨113, 115, 8, 34, 7, 1, false⟩, ⟨115, 117, 8, 34, 7, 1, false⟩,
   ⟨117, 119, 8, 34, 6, 1, false⟩, ⟨119, 121, 8, 34, 6, 1, false⟩, ⟨121, 123, 8, 33, 6, 1, false⟩,
   ⟨123, 125, 8, 33, 6, 1, false⟩, ⟨125, 127, 8, 33, 6, 1, false⟩, ⟨127, 129, 8, 33, 6, 1, false⟩,
   ⟨129, 133, 8, 32, 9, 1, false⟩, ⟨133, 137, 8, 32, 7, 1, false⟩, ⟨137, 141, 8, 31, 6, 1, false⟩,
   ⟨141, 145, 8, 31, 6, 1, false⟩, ⟨145, 149, 8, 30, 6, 1, false⟩, ⟨149, 153, 8, 30, 6, 1, false⟩,
   ⟨153, 157, 8, 29, 5, 1, false⟩, ⟨157, 161, 8, 29, 5, 1, false⟩, ⟨161, 165, 8, 28, 5, 1, false⟩,
   ⟨165, 169, 8, 28, 5, 1, false⟩, ⟨169, 177, 8, 27, 8, 1, false⟩, ⟨177, 185, 8, 26, 6, 1, false⟩,
   ⟨185, 193, 8, 25, 6, 1, false⟩, ⟨193, 201, 8, 24, 6, 0, false⟩, ⟨201, 209, 8, 23, 6, 0, false⟩,
   ⟨209, 217, 8, 22, 5, 0, false⟩, ⟨217, 225, 8, 21, 5, 0, false⟩, ⟨225, 233, 8, 20, 5, 0, false⟩,
   ⟨233, 241, 8, 19, 5, 0, false⟩, ⟨241, 249, 8, 18, 4, 0, false⟩, ⟨249, 265, 8, 17, 9, 0, false⟩,
   ⟨265, 281, 8, 15, 6, 0, false⟩, ⟨281, 297, 8, 13, 6, 0, false⟩, ⟨297, 313, 8, 11, 5, 0, false⟩,
   ⟨313, 329, 8, 9, 5, 0, false⟩, ⟨329, 345, 8, 7, 5, 0, false⟩, ⟨345, 361, 8, 5, 4, 0, false⟩,
   ⟨361, 384, 8, 3, 3, 0, false⟩]
theorem pcp001_od11_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp001_pPos pcp001_pNeg pcp001_pPosCol pcp001_pNegCol
      515 517 1280 1290 1000 11 48 1 384 8 96 8 pcp001_od11_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp001_od11_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od11_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od11_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od11_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od11_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od11_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od11_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od11_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od11_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od11_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od11_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od11_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od11_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od11_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od11_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od11_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od11_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od11_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od11_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od11_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od11_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od11_s0_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od11_s0_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od11_s0_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od11_s0_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od11_s0_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od11_s0_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od11_s0_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od11_s0_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od11_s0_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od11_s0_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od11_s0_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od11_s0_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od11_s0_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od11_s0_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od11_s0_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od11_s0_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od11_s0_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od11_s0_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od11_s0_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od11_s0_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od11_s0_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od11_s0_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od11_s0_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od11_s0_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od11_s0_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od11_s0_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od11_s0_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od11_s0_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od11_s0_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od11_s0_50 <|
  checkOddSegFast_nil (by decide)

theorem pcp001_od11_s0 :
    OnRect 515 517 1280 1290 1000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp001_alpha 48 1 11
        96 8 384 8) :=
  pcp001_oddSeg 11 96 8 (by decide) 384 8 (by decide)
    pcp001_od11_s0_boxes rfl pcp001_od11_s0_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
