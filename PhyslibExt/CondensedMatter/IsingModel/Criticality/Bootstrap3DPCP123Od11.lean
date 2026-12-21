/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP123Core

/-!
# Parent Odd Continuum Chunk 11 for `[103/200,129/250]x[2201/1600,4407/3200]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp123_od11_s0_0 :
    pcp123_odBoxOk 11
      ⟨96, 97, 8, 36, 7, 1, true⟩ = true := by
  decide +kernel
theorem pcp123_od11_s0_1 :
    pcp123_odBoxOk 11
      ⟨97, 98, 8, 36, 8, 1, true⟩ = true := by
  decide +kernel
theorem pcp123_od11_s0_2 :
    pcp123_odBoxOk 11
      ⟨98, 99, 8, 36, 8, 1, true⟩ = true := by
  decide +kernel
theorem pcp123_od11_s0_3 :
    pcp123_odBoxOk 11
      ⟨99, 100, 8, 36, 8, 1, true⟩ = true := by
  decide +kernel
theorem pcp123_od11_s0_4 :
    pcp123_odBoxOk 11
      ⟨100, 101, 8, 36, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od11_s0_5 :
    pcp123_odBoxOk 11
      ⟨101, 102, 8, 36, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od11_s0_6 :
    pcp123_odBoxOk 11
      ⟨102, 103, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od11_s0_7 :
    pcp123_odBoxOk 11
      ⟨103, 104, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od11_s0_8 :
    pcp123_odBoxOk 11
      ⟨104, 105, 8, 35, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od11_s0_9 :
    pcp123_odBoxOk 11
      ⟨105, 106, 8, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od11_s0_10 :
    pcp123_odBoxOk 11
      ⟨106, 107, 8, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od11_s0_11 :
    pcp123_odBoxOk 11
      ⟨107, 109, 8, 35, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od11_s0_12 :
    pcp123_odBoxOk 11
      ⟨109, 111, 8, 35, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od11_s0_13 :
    pcp123_odBoxOk 11
      ⟨111, 113, 8, 35, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od11_s0_14 :
    pcp123_odBoxOk 11
      ⟨113, 115, 8, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od11_s0_15 :
    pcp123_odBoxOk 11
      ⟨115, 117, 8, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od11_s0_16 :
    pcp123_odBoxOk 11
      ⟨117, 119, 8, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od11_s0_17 :
    pcp123_odBoxOk 11
      ⟨119, 121, 8, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od11_s0_18 :
    pcp123_odBoxOk 11
      ⟨121, 123, 8, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od11_s0_19 :
    pcp123_odBoxOk 11
      ⟨123, 125, 8, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od11_s0_20 :
    pcp123_odBoxOk 11
      ⟨125, 127, 8, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od11_s0_21 :
    pcp123_odBoxOk 11
      ⟨127, 129, 8, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od11_s0_22 :
    pcp123_odBoxOk 11
      ⟨129, 133, 8, 32, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od11_s0_23 :
    pcp123_odBoxOk 11
      ⟨133, 137, 8, 32, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od11_s0_24 :
    pcp123_odBoxOk 11
      ⟨137, 141, 8, 31, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od11_s0_25 :
    pcp123_odBoxOk 11
      ⟨141, 145, 8, 31, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od11_s0_26 :
    pcp123_odBoxOk 11
      ⟨145, 149, 8, 30, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od11_s0_27 :
    pcp123_odBoxOk 11
      ⟨149, 153, 8, 30, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od11_s0_28 :
    pcp123_odBoxOk 11
      ⟨153, 157, 8, 29, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od11_s0_29 :
    pcp123_odBoxOk 11
      ⟨157, 161, 8, 29, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od11_s0_30 :
    pcp123_odBoxOk 11
      ⟨161, 165, 8, 28, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od11_s0_31 :
    pcp123_odBoxOk 11
      ⟨165, 169, 8, 28, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od11_s0_32 :
    pcp123_odBoxOk 11
      ⟨169, 173, 8, 27, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od11_s0_33 :
    pcp123_odBoxOk 11
      ⟨173, 177, 8, 27, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od11_s0_34 :
    pcp123_odBoxOk 11
      ⟨177, 181, 8, 26, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od11_s0_35 :
    pcp123_odBoxOk 11
      ⟨181, 185, 8, 26, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od11_s0_36 :
    pcp123_odBoxOk 11
      ⟨185, 189, 8, 25, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od11_s0_37 :
    pcp123_odBoxOk 11
      ⟨189, 193, 8, 25, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od11_s0_38 :
    pcp123_odBoxOk 11
      ⟨193, 197, 8, 24, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od11_s0_39 :
    pcp123_odBoxOk 11
      ⟨197, 205, 8, 24, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od11_s0_40 :
    pcp123_odBoxOk 11
      ⟨205, 213, 8, 23, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od11_s0_41 :
    pcp123_odBoxOk 11
      ⟨213, 221, 8, 22, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od11_s0_42 :
    pcp123_odBoxOk 11
      ⟨221, 229, 8, 21, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od11_s0_43 :
    pcp123_odBoxOk 11
      ⟨229, 237, 8, 20, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od11_s0_44 :
    pcp123_odBoxOk 11
      ⟨237, 245, 8, 19, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od11_s0_45 :
    pcp123_odBoxOk 11
      ⟨245, 253, 8, 18, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od11_s0_46 :
    pcp123_odBoxOk 11
      ⟨253, 261, 8, 17, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od11_s0_47 :
    pcp123_odBoxOk 11
      ⟨261, 269, 8, 16, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od11_s0_48 :
    pcp123_odBoxOk 11
      ⟨269, 277, 8, 15, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od11_s0_49 :
    pcp123_odBoxOk 11
      ⟨277, 285, 8, 14, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od11_s0_50 :
    pcp123_odBoxOk 11
      ⟨285, 293, 8, 13, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od11_s0_51 :
    pcp123_odBoxOk 11
      ⟨293, 309, 8, 12, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od11_s0_52 :
    pcp123_odBoxOk 11
      ⟨309, 325, 8, 10, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od11_s0_53 :
    pcp123_odBoxOk 11
      ⟨325, 341, 8, 8, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od11_s0_54 :
    pcp123_odBoxOk 11
      ⟨341, 357, 8, 6, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od11_s0_55 :
    pcp123_odBoxOk 11
      ⟨714, 741, 16, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od11_s0_56 :
    pcp123_odBoxOk 11
      ⟨741, 768, 16, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp123_od11_s0_boxes : List OddFastBox :=
  [⟨96, 97, 8, 36, 7, 1, true⟩, ⟨97, 98, 8, 36, 8, 1, true⟩, ⟨98, 99, 8, 36, 8, 1, true⟩,
   ⟨99, 100, 8, 36, 8, 1, true⟩, ⟨100, 101, 8, 36, 8, 1, false⟩, ⟨101, 102, 8, 36, 8, 1, false⟩,
   ⟨102, 103, 8, 36, 7, 1, false⟩, ⟨103, 104, 8, 36, 7, 1, false⟩, ⟨104, 105, 8, 35, 7, 1, false⟩,
   ⟨105, 106, 8, 35, 6, 1, false⟩, ⟨106, 107, 8, 35, 6, 1, false⟩, ⟨107, 109, 8, 35, 9, 1, false⟩,
   ⟨109, 111, 8, 35, 7, 1, false⟩, ⟨111, 113, 8, 35, 7, 1, false⟩, ⟨113, 115, 8, 34, 6, 1, false⟩,
   ⟨115, 117, 8, 34, 6, 1, false⟩, ⟨117, 119, 8, 34, 6, 1, false⟩, ⟨119, 121, 8, 34, 6, 1, false⟩,
   ⟨121, 123, 8, 33, 5, 1, false⟩, ⟨123, 125, 8, 33, 5, 1, false⟩, ⟨125, 127, 8, 33, 5, 1, false⟩,
   ⟨127, 129, 8, 33, 5, 1, false⟩, ⟨129, 133, 8, 32, 8, 1, false⟩, ⟨133, 137, 8, 32, 7, 1, false⟩,
   ⟨137, 141, 8, 31, 6, 1, false⟩, ⟨141, 145, 8, 31, 6, 1, false⟩, ⟨145, 149, 8, 30, 6, 1, false⟩,
   ⟨149, 153, 8, 30, 7, 0, false⟩, ⟨153, 157, 8, 29, 6, 0, false⟩, ⟨157, 161, 8, 29, 6, 0, false⟩,
   ⟨161, 165, 8, 28, 6, 0, false⟩, ⟨165, 169, 8, 28, 5, 0, false⟩, ⟨169, 173, 8, 27, 5, 0, false⟩,
   ⟨173, 177, 8, 27, 5, 0, false⟩, ⟨177, 181, 8, 26, 5, 0, false⟩, ⟨181, 185, 8, 26, 5, 0, false⟩,
   ⟨185, 189, 8, 25, 5, 0, false⟩, ⟨189, 193, 8, 25, 5, 0, false⟩, ⟨193, 197, 8, 24, 5, 0, false⟩,
   ⟨197, 205, 8, 24, 7, 1, false⟩, ⟨205, 213, 8, 23, 6, 0, false⟩, ⟨213, 221, 8, 22, 6, 0, false⟩,
   ⟨221, 229, 8, 21, 5, 0, false⟩, ⟨229, 237, 8, 20, 5, 0, false⟩, ⟨237, 245, 8, 19, 5, 0, false⟩,
   ⟨245, 253, 8, 18, 5, 0, false⟩, ⟨253, 261, 8, 17, 5, 0, false⟩, ⟨261, 269, 8, 16, 5, 0, false⟩,
   ⟨269, 277, 8, 15, 4, 0, false⟩, ⟨277, 285, 8, 14, 4, 0, false⟩, ⟨285, 293, 8, 13, 4, 0, false⟩,
   ⟨293, 309, 8, 12, 7, 1, false⟩, ⟨309, 325, 8, 10, 6, 0, false⟩, ⟨325, 341, 8, 8, 5, 0, false⟩,
   ⟨341, 357, 8, 6, 5, 0, false⟩, ⟨714, 741, 16, 4, 4, 0, false⟩, ⟨741, 768, 16, 2, 2, 0, false⟩]
theorem pcp123_od11_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp123_pPos pcp123_pNeg pcp123_pPosCol pcp123_pNegCol
      8240 8256 22010 22035 16000 11 48 1 768 16 96 8 pcp123_od11_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp123_od11_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od11_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od11_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od11_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od11_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od11_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od11_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od11_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od11_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od11_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od11_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od11_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od11_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od11_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od11_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od11_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od11_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od11_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od11_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od11_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od11_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od11_s0_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od11_s0_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od11_s0_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od11_s0_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od11_s0_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od11_s0_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od11_s0_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od11_s0_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od11_s0_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od11_s0_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od11_s0_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od11_s0_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od11_s0_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od11_s0_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od11_s0_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od11_s0_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od11_s0_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od11_s0_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od11_s0_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od11_s0_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od11_s0_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od11_s0_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od11_s0_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od11_s0_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od11_s0_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od11_s0_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od11_s0_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od11_s0_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od11_s0_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od11_s0_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od11_s0_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od11_s0_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od11_s0_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od11_s0_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od11_s0_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od11_s0_56 <|
  checkOddSegFast_nil (by decide)

theorem pcp123_od11_s0 :
    OnRect 8240 8256 22010 22035 16000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp123_alpha 48 1 11
        96 8 768 16) :=
  pcp123_oddSeg 11 96 8 (by decide) 768 16 (by decide)
    pcp123_od11_s0_boxes rfl pcp123_od11_s0_ok

theorem pcp123_od12_s0_0 :
    pcp123_odBoxOk 12
      ⟨104, 105, 8, 35, 6, 1, true⟩ = true := by
  decide +kernel
theorem pcp123_od12_s0_1 :
    pcp123_odBoxOk 12
      ⟨105, 106, 8, 35, 6, 1, true⟩ = true := by
  decide +kernel
theorem pcp123_od12_s0_2 :
    pcp123_odBoxOk 12
      ⟨106, 107, 8, 35, 6, 1, true⟩ = true := by
  decide +kernel
theorem pcp123_od12_s0_3 :
    pcp123_odBoxOk 12
      ⟨107, 108, 8, 35, 6, 1, true⟩ = true := by
  decide +kernel
theorem pcp123_od12_s0_4 :
    pcp123_odBoxOk 12
      ⟨108, 109, 8, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od12_s0_5 :
    pcp123_odBoxOk 12
      ⟨109, 110, 8, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od12_s0_6 :
    pcp123_odBoxOk 12
      ⟨110, 111, 8, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od12_s0_7 :
    pcp123_odBoxOk 12
      ⟨111, 112, 8, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od12_s0_8 :
    pcp123_odBoxOk 12
      ⟨56, 57, 4, 34, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od12_s0_9 :
    pcp123_odBoxOk 12
      ⟨57, 58, 4, 34, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od12_s0_10 :
    pcp123_odBoxOk 12
      ⟨58, 59, 4, 34, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od12_s0_11 :
    pcp123_odBoxOk 12
      ⟨59, 60, 4, 34, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od12_s0_12 :
    pcp123_odBoxOk 12
      ⟨60, 61, 4, 33, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od12_s0_13 :
    pcp123_odBoxOk 12
      ⟨61, 62, 4, 33, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od12_s0_14 :
    pcp123_odBoxOk 12
      ⟨62, 63, 4, 33, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od12_s0_15 :
    pcp123_odBoxOk 12
      ⟨63, 64, 4, 33, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od12_s0_16 :
    pcp123_odBoxOk 12
      ⟨64, 65, 4, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od12_s0_17 :
    pcp123_odBoxOk 12
      ⟨65, 66, 4, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od12_s0_18 :
    pcp123_odBoxOk 12
      ⟨66, 67, 4, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od12_s0_19 :
    pcp123_odBoxOk 12
      ⟨67, 68, 4, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od12_s0_20 :
    pcp123_odBoxOk 12
      ⟨34, 35, 2, 31, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od12_s0_21 :
    pcp123_odBoxOk 12
      ⟨35, 36, 2, 31, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od12_s0_22 :
    pcp123_odBoxOk 12
      ⟨36, 37, 2, 30, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od12_s0_23 :
    pcp123_odBoxOk 12
      ⟨37, 38, 2, 30, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od12_s0_24 :
    pcp123_odBoxOk 12
      ⟨38, 39, 2, 29, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od12_s0_25 :
    pcp123_odBoxOk 12
      ⟨39, 40, 2, 29, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od12_s0_26 :
    pcp123_odBoxOk 12
      ⟨40, 41, 2, 28, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od12_s0_27 :
    pcp123_odBoxOk 12
      ⟨41, 42, 2, 28, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od12_s0_28 :
    pcp123_odBoxOk 12
      ⟨42, 43, 2, 27, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od12_s0_29 :
    pcp123_odBoxOk 12
      ⟨43, 44, 2, 27, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od12_s0_30 :
    pcp123_odBoxOk 12
      ⟨44, 45, 2, 26, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od12_s0_31 :
    pcp123_odBoxOk 12
      ⟨45, 46, 2, 26, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od12_s0_32 :
    pcp123_odBoxOk 12
      ⟨46, 47, 2, 25, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od12_s0_33 :
    pcp123_odBoxOk 12
      ⟨47, 48, 2, 25, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od12_s0_34 :
    pcp123_odBoxOk 12
      ⟨48, 49, 2, 24, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od12_s0_35 :
    pcp123_odBoxOk 12
      ⟨49, 51, 2, 24, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od12_s0_36 :
    pcp123_odBoxOk 12
      ⟨51, 53, 2, 23, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od12_s0_37 :
    pcp123_odBoxOk 12
      ⟨53, 55, 2, 22, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od12_s0_38 :
    pcp123_odBoxOk 12
      ⟨55, 57, 2, 21, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od12_s0_39 :
    pcp123_odBoxOk 12
      ⟨57, 59, 2, 20, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od12_s0_40 :
    pcp123_odBoxOk 12
      ⟨59, 61, 2, 19, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od12_s0_41 :
    pcp123_odBoxOk 12
      ⟨61, 63, 2, 18, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od12_s0_42 :
    pcp123_odBoxOk 12
      ⟨63, 65, 2, 17, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od12_s0_43 :
    pcp123_odBoxOk 12
      ⟨65, 67, 2, 16, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od12_s0_44 :
    pcp123_odBoxOk 12
      ⟨67, 69, 2, 15, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od12_s0_45 :
    pcp123_odBoxOk 12
      ⟨69, 71, 2, 14, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od12_s0_46 :
    pcp123_odBoxOk 12
      ⟨71, 73, 2, 13, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od12_s0_47 :
    pcp123_odBoxOk 12
      ⟨73, 75, 2, 12, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od12_s0_48 :
    pcp123_odBoxOk 12
      ⟨75, 77, 2, 11, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od12_s0_49 :
    pcp123_odBoxOk 12
      ⟨77, 79, 2, 10, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od12_s0_50 :
    pcp123_odBoxOk 12
      ⟨79, 81, 2, 9, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od12_s0_51 :
    pcp123_odBoxOk 12
      ⟨81, 83, 2, 8, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od12_s0_52 :
    pcp123_odBoxOk 12
      ⟨83, 87, 2, 7, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od12_s0_53 :
    pcp123_odBoxOk 12
      ⟨87, 91, 2, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od12_s0_54 :
    pcp123_odBoxOk 12
      ⟨182, 187, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od12_s0_55 :
    pcp123_odBoxOk 12
      ⟨187, 192, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp123_od12_s0_boxes : List OddFastBox :=
  [⟨104, 105, 8, 35, 6, 1, true⟩, ⟨105, 106, 8, 35, 6, 1, true⟩, ⟨106, 107, 8, 35, 6, 1, true⟩,
   ⟨107, 108, 8, 35, 6, 1, true⟩, ⟨108, 109, 8, 35, 6, 1, false⟩, ⟨109, 110, 8, 35, 6, 1, false⟩,
   ⟨110, 111, 8, 35, 6, 1, false⟩, ⟨111, 112, 8, 35, 6, 1, false⟩, ⟨56, 57, 4, 34, 10, 1, false⟩,
   ⟨57, 58, 4, 34, 8, 1, false⟩, ⟨58, 59, 4, 34, 7, 1, false⟩, ⟨59, 60, 4, 34, 7, 1, false⟩,
   ⟨60, 61, 4, 33, 6, 1, false⟩, ⟨61, 62, 4, 33, 6, 1, false⟩, ⟨62, 63, 4, 33, 6, 1, false⟩,
   ⟨63, 64, 4, 33, 6, 1, false⟩, ⟨64, 65, 4, 32, 5, 1, false⟩, ⟨65, 66, 4, 32, 5, 1, false⟩,
   ⟨66, 67, 4, 32, 5, 1, false⟩, ⟨67, 68, 4, 32, 5, 1, false⟩, ⟨34, 35, 2, 31, 7, 1, false⟩,
   ⟨35, 36, 2, 31, 6, 1, false⟩, ⟨36, 37, 2, 30, 6, 1, false⟩, ⟨37, 38, 2, 30, 6, 1, false⟩,
   ⟨38, 39, 2, 29, 5, 1, false⟩, ⟨39, 40, 2, 29, 6, 0, false⟩, ⟨40, 41, 2, 28, 6, 0, false⟩,
   ⟨41, 42, 2, 28, 5, 0, false⟩, ⟨42, 43, 2, 27, 5, 0, false⟩, ⟨43, 44, 2, 27, 5, 0, false⟩,
   ⟨44, 45, 2, 26, 5, 0, false⟩, ⟨45, 46, 2, 26, 5, 0, false⟩, ⟨46, 47, 2, 25, 5, 0, false⟩,
   ⟨47, 48, 2, 25, 5, 0, false⟩, ⟨48, 49, 2, 24, 5, 0, false⟩, ⟨49, 51, 2, 24, 7, 1, false⟩,
   ⟨51, 53, 2, 23, 6, 1, false⟩, ⟨53, 55, 2, 22, 6, 0, false⟩, ⟨55, 57, 2, 21, 6, 0, false⟩,
   ⟨57, 59, 2, 20, 5, 0, false⟩, ⟨59, 61, 2, 19, 5, 0, false⟩, ⟨61, 63, 2, 18, 5, 0, false⟩,
   ⟨63, 65, 2, 17, 5, 0, false⟩, ⟨65, 67, 2, 16, 5, 0, false⟩, ⟨67, 69, 2, 15, 5, 0, false⟩,
   ⟨69, 71, 2, 14, 5, 0, false⟩, ⟨71, 73, 2, 13, 5, 0, false⟩, ⟨73, 75, 2, 12, 4, 0, false⟩,
   ⟨75, 77, 2, 11, 4, 0, false⟩, ⟨77, 79, 2, 10, 4, 0, false⟩, ⟨79, 81, 2, 9, 4, 0, false⟩,
   ⟨81, 83, 2, 8, 4, 0, false⟩, ⟨83, 87, 2, 7, 7, 0, false⟩, ⟨87, 91, 2, 5, 5, 0, false⟩,
   ⟨182, 187, 4, 3, 3, 0, false⟩, ⟨187, 192, 4, 2, 2, 0, false⟩]
theorem pcp123_od12_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp123_pPos pcp123_pNeg pcp123_pPosCol pcp123_pNegCol
      8240 8256 22010 22035 16000 12 48 1 192 4 104 8 pcp123_od12_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp123_od12_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od12_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od12_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od12_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od12_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od12_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od12_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od12_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od12_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od12_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od12_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od12_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od12_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od12_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od12_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od12_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od12_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od12_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od12_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od12_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od12_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od12_s0_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od12_s0_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od12_s0_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od12_s0_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od12_s0_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od12_s0_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od12_s0_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od12_s0_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od12_s0_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od12_s0_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od12_s0_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od12_s0_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od12_s0_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od12_s0_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od12_s0_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od12_s0_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od12_s0_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od12_s0_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od12_s0_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od12_s0_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od12_s0_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od12_s0_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od12_s0_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od12_s0_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od12_s0_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od12_s0_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od12_s0_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od12_s0_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od12_s0_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od12_s0_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od12_s0_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od12_s0_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od12_s0_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od12_s0_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od12_s0_55 <|
  checkOddSegFast_nil (by decide)

theorem pcp123_od12_s0 :
    OnRect 8240 8256 22010 22035 16000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp123_alpha 48 1 12
        104 8 192 4) :=
  pcp123_oddSeg 12 104 8 (by decide) 192 4 (by decide)
    pcp123_od12_s0_boxes rfl pcp123_od12_s0_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
