/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP076Core

/-!
# Parent Odd Continuum Chunk 7 for `[1021/2000,64/125]x[511/400,103/80]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp076_od7_s0_0 :
    pcp076_odBoxOk 7
      ⟨64, 65, 8, 40, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp076_od7_s0_1 :
    pcp076_odBoxOk 7
      ⟨130, 131, 16, 40, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp076_od7_s0_2 :
    pcp076_odBoxOk 7
      ⟨131, 132, 16, 40, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp076_od7_s0_3 :
    pcp076_odBoxOk 7
      ⟨132, 133, 16, 40, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp076_od7_s0_4 :
    pcp076_odBoxOk 7
      ⟨266, 267, 32, 40, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp076_od7_s0_5 :
    pcp076_odBoxOk 7
      ⟨267, 268, 32, 40, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp076_od7_s0_6 :
    pcp076_odBoxOk 7
      ⟨268, 269, 32, 40, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp076_od7_s0_7 :
    pcp076_odBoxOk 7
      ⟨269, 270, 32, 40, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp076_od7_s0_8 :
    pcp076_odBoxOk 7
      ⟨270, 271, 32, 40, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp076_od7_s0_9 :
    pcp076_odBoxOk 7
      ⟨271, 272, 32, 40, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp076_od7_s0_10 :
    pcp076_odBoxOk 7
      ⟨272, 273, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp076_od7_s0_11 :
    pcp076_odBoxOk 7
      ⟨273, 274, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp076_od7_s0_12 :
    pcp076_odBoxOk 7
      ⟨274, 275, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp076_od7_s0_13 :
    pcp076_odBoxOk 7
      ⟨275, 276, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp076_od7_s0_14 :
    pcp076_odBoxOk 7
      ⟨138, 139, 16, 40, 13, 2, false⟩ = true := by
  decide +kernel
theorem pcp076_od7_s0_15 :
    pcp076_odBoxOk 7
      ⟨139, 140, 16, 40, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp076_od7_s0_16 :
    pcp076_odBoxOk 7
      ⟨140, 141, 16, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp076_od7_s0_17 :
    pcp076_odBoxOk 7
      ⟨141, 142, 16, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp076_od7_s0_18 :
    pcp076_odBoxOk 7
      ⟨142, 143, 16, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp076_od7_s0_19 :
    pcp076_odBoxOk 7
      ⟨143, 144, 16, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp076_od7_s0_20 :
    pcp076_odBoxOk 7
      ⟨144, 145, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp076_od7_s0_21 :
    pcp076_odBoxOk 7
      ⟨145, 146, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp076_od7_s0_22 :
    pcp076_odBoxOk 7
      ⟨146, 147, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp076_od7_s0_23 :
    pcp076_odBoxOk 7
      ⟨147, 148, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp076_od7_s0_24 :
    pcp076_odBoxOk 7
      ⟨148, 149, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp076_od7_s0_25 :
    pcp076_odBoxOk 7
      ⟨149, 151, 16, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp076_od7_s0_26 :
    pcp076_odBoxOk 7
      ⟨151, 153, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp076_od7_s0_27 :
    pcp076_odBoxOk 7
      ⟨153, 155, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp076_od7_s0_28 :
    pcp076_odBoxOk 7
      ⟨155, 157, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp076_od7_s0_29 :
    pcp076_odBoxOk 7
      ⟨157, 159, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp076_od7_s0_30 :
    pcp076_odBoxOk 7
      ⟨159, 161, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp076_od7_s0_31 :
    pcp076_odBoxOk 7
      ⟨161, 163, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp076_od7_s0_32 :
    pcp076_odBoxOk 7
      ⟨163, 165, 16, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp076_od7_s0_33 :
    pcp076_odBoxOk 7
      ⟨165, 167, 16, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp076_od7_s0_34 :
    pcp076_odBoxOk 7
      ⟨167, 169, 16, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp076_od7_s0_35 :
    pcp076_odBoxOk 7
      ⟨169, 173, 16, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp076_od7_s0_36 :
    pcp076_odBoxOk 7
      ⟨173, 177, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp076_od7_s0_37 :
    pcp076_odBoxOk 7
      ⟨177, 181, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp076_od7_s0_38 :
    pcp076_odBoxOk 7
      ⟨181, 185, 16, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp076_od7_s0_39 :
    pcp076_odBoxOk 7
      ⟨185, 189, 16, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp076_od7_s0_40 :
    pcp076_odBoxOk 7
      ⟨189, 193, 16, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp076_od7_s0_41 :
    pcp076_odBoxOk 7
      ⟨193, 197, 16, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp076_od7_s0_42 :
    pcp076_odBoxOk 7
      ⟨197, 201, 16, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp076_od7_s0_43 :
    pcp076_odBoxOk 7
      ⟨201, 205, 16, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp076_od7_s0_44 :
    pcp076_odBoxOk 7
      ⟨205, 209, 16, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp076_od7_s0_45 :
    pcp076_odBoxOk 7
      ⟨209, 217, 16, 35, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp076_od7_s0_46 :
    pcp076_odBoxOk 7
      ⟨217, 225, 16, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp076_od7_s0_47 :
    pcp076_odBoxOk 7
      ⟨225, 233, 16, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp076_od7_s0_48 :
    pcp076_odBoxOk 7
      ⟨233, 241, 16, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp076_od7_s0_49 :
    pcp076_odBoxOk 7
      ⟨241, 249, 16, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp076_od7_s0_50 :
    pcp076_odBoxOk 7
      ⟨249, 257, 16, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp076_od7_s0_51 :
    pcp076_odBoxOk 7
      ⟨257, 265, 16, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp076_od7_s0_52 :
    pcp076_odBoxOk 7
      ⟨265, 273, 16, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp076_od7_s0_53 :
    pcp076_odBoxOk 7
      ⟨273, 281, 16, 31, 9, 0, false⟩ = true := by
  decide +kernel
theorem pcp076_od7_s0_54 :
    pcp076_odBoxOk 7
      ⟨281, 289, 16, 31, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp076_od7_s0_55 :
    pcp076_odBoxOk 7
      ⟨289, 305, 16, 30, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp076_od7_s0_56 :
    pcp076_odBoxOk 7
      ⟨305, 321, 16, 29, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp076_od7_s0_57 :
    pcp076_odBoxOk 7
      ⟨321, 337, 16, 28, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp076_od7_s0_58 :
    pcp076_odBoxOk 7
      ⟨337, 353, 16, 27, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp076_od7_s0_59 :
    pcp076_odBoxOk 7
      ⟨353, 369, 16, 26, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp076_od7_s0_60 :
    pcp076_odBoxOk 7
      ⟨369, 385, 16, 25, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp076_od7_s0_61 :
    pcp076_odBoxOk 7
      ⟨385, 401, 16, 24, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp076_od7_s0_62 :
    pcp076_odBoxOk 7
      ⟨401, 417, 16, 23, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp076_od7_s0_63 :
    pcp076_odBoxOk 7
      ⟨417, 433, 16, 22, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp076_od7_s0_64 :
    pcp076_odBoxOk 7
      ⟨433, 449, 16, 21, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp076_od7_s0_65 :
    pcp076_odBoxOk 7
      ⟨449, 465, 16, 20, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp076_od7_s0_66 :
    pcp076_odBoxOk 7
      ⟨465, 497, 16, 19, 11, 0, false⟩ = true := by
  decide +kernel
theorem pcp076_od7_s0_67 :
    pcp076_odBoxOk 7
      ⟨497, 529, 16, 17, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp076_od7_s0_68 :
    pcp076_odBoxOk 7
      ⟨529, 561, 16, 15, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp076_od7_s0_69 :
    pcp076_odBoxOk 7
      ⟨561, 593, 16, 13, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp076_od7_s0_70 :
    pcp076_odBoxOk 7
      ⟨593, 625, 16, 11, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp076_od7_s0_71 :
    pcp076_odBoxOk 7
      ⟨625, 657, 16, 9, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp076_od7_s0_72 :
    pcp076_odBoxOk 7
      ⟨657, 689, 16, 7, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp076_od7_s0_73 :
    pcp076_odBoxOk 7
      ⟨689, 721, 16, 5, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp076_od7_s0_74 :
    pcp076_odBoxOk 7
      ⟨721, 768, 16, 3, 3, 0, false⟩ = true := by
  decide +kernel
def pcp076_od7_s0_boxes : List OddFastBox :=
  [⟨64, 65, 8, 40, 11, 1, true⟩, ⟨130, 131, 16, 40, 9, 1, true⟩, ⟨131, 132, 16, 40, 10, 1, true⟩,
   ⟨132, 133, 16, 40, 11, 1, true⟩, ⟨266, 267, 32, 40, 9, 1, true⟩,
   ⟨267, 268, 32, 40, 10, 1, true⟩, ⟨268, 269, 32, 40, 10, 1, true⟩,
   ⟨269, 270, 32, 40, 10, 1, true⟩, ⟨270, 271, 32, 40, 10, 1, true⟩,
   ⟨271, 272, 32, 40, 10, 1, true⟩, ⟨272, 273, 32, 40, 10, 1, false⟩,
   ⟨273, 274, 32, 40, 10, 1, false⟩, ⟨274, 275, 32, 40, 9, 1, false⟩,
   ⟨275, 276, 32, 40, 9, 1, false⟩, ⟨138, 139, 16, 40, 13, 2, false⟩,
   ⟨139, 140, 16, 40, 10, 1, false⟩, ⟨140, 141, 16, 40, 9, 1, false⟩,
   ⟨141, 142, 16, 40, 9, 1, false⟩, ⟨142, 143, 16, 40, 9, 1, false⟩,
   ⟨143, 144, 16, 40, 8, 1, false⟩, ⟨144, 145, 16, 39, 8, 1, false⟩,
   ⟨145, 146, 16, 39, 8, 1, false⟩, ⟨146, 147, 16, 39, 8, 1, false⟩,
   ⟨147, 148, 16, 39, 7, 1, false⟩, ⟨148, 149, 16, 39, 7, 1, false⟩,
   ⟨149, 151, 16, 39, 9, 1, false⟩, ⟨151, 153, 16, 39, 8, 1, false⟩,
   ⟨153, 155, 16, 39, 8, 1, false⟩, ⟨155, 157, 16, 39, 7, 1, false⟩,
   ⟨157, 159, 16, 39, 7, 1, false⟩, ⟨159, 161, 16, 39, 7, 1, false⟩,
   ⟨161, 163, 16, 38, 7, 1, false⟩, ⟨163, 165, 16, 38, 6, 1, false⟩,
   ⟨165, 167, 16, 38, 6, 1, false⟩, ⟨167, 169, 16, 38, 6, 1, false⟩,
   ⟨169, 173, 16, 38, 9, 1, false⟩, ⟨173, 177, 16, 38, 7, 1, false⟩,
   ⟨177, 181, 16, 37, 7, 1, false⟩, ⟨181, 185, 16, 37, 6, 1, false⟩,
   ⟨185, 189, 16, 37, 6, 1, false⟩, ⟨189, 193, 16, 37, 6, 1, false⟩,
   ⟨193, 197, 16, 36, 5, 1, false⟩, ⟨197, 201, 16, 36, 5, 1, false⟩,
   ⟨201, 205, 16, 36, 5, 1, false⟩, ⟨205, 209, 16, 36, 5, 1, false⟩,
   ⟨209, 217, 16, 35, 7, 1, false⟩, ⟨217, 225, 16, 35, 6, 1, false⟩,
   ⟨225, 233, 16, 34, 6, 1, false⟩, ⟨233, 241, 16, 34, 5, 1, false⟩,
   ⟨241, 249, 16, 33, 5, 1, false⟩, ⟨249, 257, 16, 33, 5, 1, false⟩,
   ⟨257, 265, 16, 32, 5, 1, false⟩, ⟨265, 273, 16, 32, 5, 1, false⟩,
   ⟨273, 281, 16, 31, 9, 0, false⟩, ⟨281, 289, 16, 31, 5, 0, false⟩,
   ⟨289, 305, 16, 30, 7, 1, false⟩, ⟨305, 321, 16, 29, 6, 1, false⟩,
   ⟨321, 337, 16, 28, 7, 0, false⟩, ⟨337, 353, 16, 27, 5, 0, false⟩,
   ⟨353, 369, 16, 26, 5, 0, false⟩, ⟨369, 385, 16, 25, 5, 0, false⟩,
   ⟨385, 401, 16, 24, 5, 0, false⟩, ⟨401, 417, 16, 23, 4, 0, false⟩,
   ⟨417, 433, 16, 22, 4, 0, false⟩, ⟨433, 449, 16, 21, 4, 0, false⟩,
   ⟨449, 465, 16, 20, 4, 0, false⟩, ⟨465, 497, 16, 19, 11, 0, false⟩,
   ⟨497, 529, 16, 17, 6, 0, false⟩, ⟨529, 561, 16, 15, 5, 0, false⟩,
   ⟨561, 593, 16, 13, 5, 0, false⟩, ⟨593, 625, 16, 11, 5, 0, false⟩,
   ⟨625, 657, 16, 9, 4, 0, false⟩, ⟨657, 689, 16, 7, 4, 0, false⟩, ⟨689, 721, 16, 5, 4, 0, false⟩,
   ⟨721, 768, 16, 3, 3, 0, false⟩]
theorem pcp076_od7_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp076_pPos pcp076_pNeg pcp076_pPosCol pcp076_pNegCol
      1021 1024 2555 2575 2000 7 48 1 768 16 64 8 pcp076_od7_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp076_od7_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od7_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od7_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od7_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od7_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od7_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od7_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od7_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od7_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od7_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od7_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od7_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od7_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od7_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od7_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od7_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od7_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od7_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od7_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od7_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od7_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od7_s0_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od7_s0_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od7_s0_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od7_s0_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od7_s0_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od7_s0_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od7_s0_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od7_s0_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od7_s0_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od7_s0_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od7_s0_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od7_s0_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od7_s0_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od7_s0_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od7_s0_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od7_s0_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od7_s0_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od7_s0_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od7_s0_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od7_s0_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od7_s0_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od7_s0_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od7_s0_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od7_s0_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od7_s0_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od7_s0_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od7_s0_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od7_s0_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od7_s0_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od7_s0_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od7_s0_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od7_s0_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od7_s0_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od7_s0_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od7_s0_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od7_s0_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od7_s0_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od7_s0_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od7_s0_59 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od7_s0_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od7_s0_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od7_s0_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od7_s0_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od7_s0_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od7_s0_65 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od7_s0_66 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od7_s0_67 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od7_s0_68 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od7_s0_69 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od7_s0_70 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od7_s0_71 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od7_s0_72 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od7_s0_73 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od7_s0_74 <|
  checkOddSegFast_nil (by decide)

theorem pcp076_od7_s0 :
    OnRect 1021 1024 2555 2575 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp076_alpha 48 1 7
        64 8 768 16) :=
  pcp076_oddSeg 7 64 8 (by decide) 768 16 (by decide)
    pcp076_od7_s0_boxes rfl pcp076_od7_s0_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
