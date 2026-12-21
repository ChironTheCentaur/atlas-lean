/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP002Core

/-!
# Parent Odd Continuum Chunk 11 for `[103/200,517/1000]x[697/500,349/250]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp002_od11_s0_0 :
    pcp002_odBoxOk 11
      ⟨96, 97, 8, 36, 9, 4, true⟩ = true := by
  decide +kernel
theorem pcp002_od11_s0_1 :
    pcp002_odBoxOk 11
      ⟨97, 98, 8, 36, 8, 1, true⟩ = true := by
  decide +kernel
theorem pcp002_od11_s0_2 :
    pcp002_odBoxOk 11
      ⟨98, 99, 8, 36, 8, 1, true⟩ = true := by
  decide +kernel
theorem pcp002_od11_s0_3 :
    pcp002_odBoxOk 11
      ⟨99, 100, 8, 36, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp002_od11_s0_4 :
    pcp002_odBoxOk 11
      ⟨200, 201, 16, 36, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od11_s0_5 :
    pcp002_odBoxOk 11
      ⟨201, 202, 16, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od11_s0_6 :
    pcp002_odBoxOk 11
      ⟨202, 203, 16, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od11_s0_7 :
    pcp002_odBoxOk 11
      ⟨203, 205, 16, 36, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od11_s0_8 :
    pcp002_odBoxOk 11
      ⟨205, 207, 16, 36, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od11_s0_9 :
    pcp002_odBoxOk 11
      ⟨207, 209, 16, 36, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od11_s0_10 :
    pcp002_odBoxOk 11
      ⟨209, 211, 16, 35, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od11_s0_11 :
    pcp002_odBoxOk 11
      ⟨211, 213, 16, 35, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od11_s0_12 :
    pcp002_odBoxOk 11
      ⟨213, 215, 16, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od11_s0_13 :
    pcp002_odBoxOk 11
      ⟨215, 219, 16, 35, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od11_s0_14 :
    pcp002_odBoxOk 11
      ⟨219, 223, 16, 35, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od11_s0_15 :
    pcp002_odBoxOk 11
      ⟨223, 227, 16, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od11_s0_16 :
    pcp002_odBoxOk 11
      ⟨227, 231, 16, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od11_s0_17 :
    pcp002_odBoxOk 11
      ⟨231, 235, 16, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od11_s0_18 :
    pcp002_odBoxOk 11
      ⟨235, 239, 16, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od11_s0_19 :
    pcp002_odBoxOk 11
      ⟨239, 243, 16, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od11_s0_20 :
    pcp002_odBoxOk 11
      ⟨243, 251, 16, 33, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od11_s0_21 :
    pcp002_odBoxOk 11
      ⟨251, 259, 16, 33, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od11_s0_22 :
    pcp002_odBoxOk 11
      ⟨259, 267, 16, 32, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od11_s0_23 :
    pcp002_odBoxOk 11
      ⟨267, 275, 16, 32, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od11_s0_24 :
    pcp002_odBoxOk 11
      ⟨275, 283, 16, 31, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od11_s0_25 :
    pcp002_odBoxOk 11
      ⟨283, 291, 16, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od11_s0_26 :
    pcp002_odBoxOk 11
      ⟨291, 299, 16, 30, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od11_s0_27 :
    pcp002_odBoxOk 11
      ⟨299, 307, 16, 30, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp002_od11_s0_28 :
    pcp002_odBoxOk 11
      ⟨307, 315, 16, 29, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp002_od11_s0_29 :
    pcp002_odBoxOk 11
      ⟨315, 323, 16, 29, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp002_od11_s0_30 :
    pcp002_odBoxOk 11
      ⟨323, 331, 16, 28, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp002_od11_s0_31 :
    pcp002_odBoxOk 11
      ⟨331, 339, 16, 28, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp002_od11_s0_32 :
    pcp002_odBoxOk 11
      ⟨339, 347, 16, 27, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp002_od11_s0_33 :
    pcp002_odBoxOk 11
      ⟨347, 355, 16, 27, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp002_od11_s0_34 :
    pcp002_odBoxOk 11
      ⟨355, 371, 16, 26, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od11_s0_35 :
    pcp002_odBoxOk 11
      ⟨371, 387, 16, 25, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od11_s0_36 :
    pcp002_odBoxOk 11
      ⟨387, 403, 16, 24, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od11_s0_37 :
    pcp002_odBoxOk 11
      ⟨403, 419, 16, 23, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp002_od11_s0_38 :
    pcp002_odBoxOk 11
      ⟨419, 435, 16, 22, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp002_od11_s0_39 :
    pcp002_odBoxOk 11
      ⟨435, 451, 16, 21, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp002_od11_s0_40 :
    pcp002_odBoxOk 11
      ⟨451, 467, 16, 20, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp002_od11_s0_41 :
    pcp002_odBoxOk 11
      ⟨467, 483, 16, 19, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp002_od11_s0_42 :
    pcp002_odBoxOk 11
      ⟨483, 499, 16, 18, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp002_od11_s0_43 :
    pcp002_odBoxOk 11
      ⟨499, 515, 16, 17, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp002_od11_s0_44 :
    pcp002_odBoxOk 11
      ⟨515, 531, 16, 16, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp002_od11_s0_45 :
    pcp002_odBoxOk 11
      ⟨531, 547, 16, 15, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp002_od11_s0_46 :
    pcp002_odBoxOk 11
      ⟨547, 563, 16, 14, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp002_od11_s0_47 :
    pcp002_odBoxOk 11
      ⟨563, 579, 16, 13, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp002_od11_s0_48 :
    pcp002_odBoxOk 11
      ⟨579, 595, 16, 12, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp002_od11_s0_49 :
    pcp002_odBoxOk 11
      ⟨595, 611, 16, 11, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp002_od11_s0_50 :
    pcp002_odBoxOk 11
      ⟨611, 643, 16, 10, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od11_s0_51 :
    pcp002_odBoxOk 11
      ⟨643, 675, 16, 8, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp002_od11_s0_52 :
    pcp002_odBoxOk 11
      ⟨675, 707, 16, 6, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp002_od11_s0_53 :
    pcp002_odBoxOk 11
      ⟨1414, 1475, 32, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp002_od11_s0_54 :
    pcp002_odBoxOk 11
      ⟨1475, 1536, 32, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp002_od11_s0_boxes : List OddFastBox :=
  [⟨96, 97, 8, 36, 9, 4, true⟩, ⟨97, 98, 8, 36, 8, 1, true⟩, ⟨98, 99, 8, 36, 8, 1, true⟩,
   ⟨99, 100, 8, 36, 9, 1, true⟩, ⟨200, 201, 16, 36, 8, 1, false⟩, ⟨201, 202, 16, 36, 7, 1, false⟩,
   ⟨202, 203, 16, 36, 7, 1, false⟩, ⟨203, 205, 16, 36, 10, 1, false⟩,
   ⟨205, 207, 16, 36, 8, 1, false⟩, ⟨207, 209, 16, 36, 8, 1, false⟩,
   ⟨209, 211, 16, 35, 7, 1, false⟩, ⟨211, 213, 16, 35, 7, 1, false⟩,
   ⟨213, 215, 16, 35, 6, 1, false⟩, ⟨215, 219, 16, 35, 8, 1, false⟩,
   ⟨219, 223, 16, 35, 7, 1, false⟩, ⟨223, 227, 16, 35, 6, 1, false⟩,
   ⟨227, 231, 16, 34, 6, 1, false⟩, ⟨231, 235, 16, 34, 6, 1, false⟩,
   ⟨235, 239, 16, 34, 6, 1, false⟩, ⟨239, 243, 16, 34, 5, 1, false⟩,
   ⟨243, 251, 16, 33, 8, 1, false⟩, ⟨251, 259, 16, 33, 7, 1, false⟩,
   ⟨259, 267, 16, 32, 6, 1, false⟩, ⟨267, 275, 16, 32, 6, 1, false⟩,
   ⟨275, 283, 16, 31, 6, 1, false⟩, ⟨283, 291, 16, 31, 5, 1, false⟩,
   ⟨291, 299, 16, 30, 5, 1, false⟩, ⟨299, 307, 16, 30, 7, 0, false⟩,
   ⟨307, 315, 16, 29, 6, 0, false⟩, ⟨315, 323, 16, 29, 6, 0, false⟩,
   ⟨323, 331, 16, 28, 6, 0, false⟩, ⟨331, 339, 16, 28, 5, 0, false⟩,
   ⟨339, 347, 16, 27, 5, 0, false⟩, ⟨347, 355, 16, 27, 5, 0, false⟩,
   ⟨355, 371, 16, 26, 8, 1, false⟩, ⟨371, 387, 16, 25, 7, 1, false⟩,
   ⟨387, 403, 16, 24, 6, 1, false⟩, ⟨403, 419, 16, 23, 7, 0, false⟩,
   ⟨419, 435, 16, 22, 6, 0, false⟩, ⟨435, 451, 16, 21, 6, 0, false⟩,
   ⟨451, 467, 16, 20, 6, 0, false⟩, ⟨467, 483, 16, 19, 5, 0, false⟩,
   ⟨483, 499, 16, 18, 5, 0, false⟩, ⟨499, 515, 16, 17, 5, 0, false⟩,
   ⟨515, 531, 16, 16, 5, 0, false⟩, ⟨531, 547, 16, 15, 5, 0, false⟩,
   ⟨547, 563, 16, 14, 5, 0, false⟩, ⟨563, 579, 16, 13, 5, 0, false⟩,
   ⟨579, 595, 16, 12, 5, 0, false⟩, ⟨595, 611, 16, 11, 5, 0, false⟩,
   ⟨611, 643, 16, 10, 7, 1, false⟩, ⟨643, 675, 16, 8, 6, 0, false⟩,
   ⟨675, 707, 16, 6, 6, 0, false⟩, ⟨1414, 1475, 32, 4, 4, 0, false⟩,
   ⟨1475, 1536, 32, 2, 2, 0, false⟩]
theorem pcp002_od11_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp002_pPos pcp002_pNeg pcp002_pPosCol pcp002_pNegCol
      515 517 1394 1396 1000 11 48 1 1536 32 96 8 pcp002_od11_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp002_od11_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od11_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od11_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od11_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od11_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od11_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od11_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od11_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od11_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od11_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od11_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od11_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od11_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od11_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od11_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od11_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od11_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od11_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od11_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od11_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od11_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od11_s0_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od11_s0_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od11_s0_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od11_s0_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od11_s0_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od11_s0_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od11_s0_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od11_s0_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od11_s0_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od11_s0_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od11_s0_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od11_s0_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od11_s0_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od11_s0_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od11_s0_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od11_s0_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od11_s0_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od11_s0_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od11_s0_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od11_s0_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od11_s0_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od11_s0_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od11_s0_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od11_s0_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od11_s0_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od11_s0_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od11_s0_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od11_s0_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od11_s0_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od11_s0_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od11_s0_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od11_s0_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od11_s0_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od11_s0_54 <|
  checkOddSegFast_nil (by decide)

theorem pcp002_od11_s0 :
    OnRect 515 517 1394 1396 1000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp002_alpha 48 1 11
        96 8 1536 32) :=
  pcp002_oddSeg 11 96 8 (by decide) 1536 32 (by decide)
    pcp002_od11_s0_boxes rfl pcp002_od11_s0_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
