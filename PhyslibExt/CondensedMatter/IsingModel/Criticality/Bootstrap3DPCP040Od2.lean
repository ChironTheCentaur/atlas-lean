/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP040Core

/-!
# Parent Odd Continuum Chunk 2 for `[1027/2000,103/200]x[101/80,509/400]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp040_od2_s0_0 :
    pcp040_odBoxOk 2
      ⟨48, 49, 16, 45, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp040_od2_s0_1 :
    pcp040_odBoxOk 2
      ⟨49, 50, 16, 45, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp040_od2_s0_2 :
    pcp040_odBoxOk 2
      ⟨50, 51, 16, 45, 13, 4, true⟩ = true := by
  decide +kernel
theorem pcp040_od2_s0_3 :
    pcp040_odBoxOk 2
      ⟨102, 103, 32, 45, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp040_od2_s0_4 :
    pcp040_odBoxOk 2
      ⟨206, 207, 64, 45, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp040_od2_s0_5 :
    pcp040_odBoxOk 2
      ⟨207, 208, 64, 45, 15, 4, true⟩ = true := by
  decide +kernel
theorem pcp040_od2_s0_6 :
    pcp040_odBoxOk 2
      ⟨1664, 1665, 512, 51, 17, 4, true⟩ = true := by
  decide +kernel
def pcp040_od2_s0_boxes : List OddFastBox :=
  [⟨48, 49, 16, 45, 11, 1, true⟩, ⟨49, 50, 16, 45, 12, 1, true⟩, ⟨50, 51, 16, 45, 13, 4, true⟩,
   ⟨102, 103, 32, 45, 13, 1, true⟩, ⟨206, 207, 64, 45, 13, 1, true⟩,
   ⟨207, 208, 64, 45, 15, 4, true⟩, ⟨1664, 1665, 512, 51, 17, 4, true⟩]
theorem pcp040_od2_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp040_pPos pcp040_pNeg pcp040_pPosCol pcp040_pNegCol
      1027 1030 2525 2545 2000 2 48 1 1665 512 48 16 pcp040_od2_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp040_od2_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od2_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od2_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od2_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od2_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od2_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od2_s0_6 <|
  checkOddSegFast_nil (by decide)

theorem pcp040_od2_s0 :
    OnRect 1027 1030 2525 2545 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp040_alpha 48 1 2
        48 16 1665 512) :=
  pcp040_oddSeg 2 48 16 (by decide) 1665 512 (by decide)
    pcp040_od2_s0_boxes rfl pcp040_od2_s0_ok

theorem pcp040_od2_s1_0 :
    pcp040_odBoxOk 2
      ⟨2489, 2491, 512, 50, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp040_od2_s1_1 :
    pcp040_odBoxOk 2
      ⟨2491, 2495, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp040_od2_s1_2 :
    pcp040_odBoxOk 2
      ⟨2495, 2503, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp040_od2_s1_3 :
    pcp040_odBoxOk 2
      ⟨2503, 2519, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp040_od2_s1_4 :
    pcp040_odBoxOk 2
      ⟨2519, 2535, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp040_od2_s1_5 :
    pcp040_odBoxOk 2
      ⟨2535, 2551, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp040_od2_s1_6 :
    pcp040_odBoxOk 2
      ⟨2551, 2583, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp040_od2_s1_7 :
    pcp040_odBoxOk 2
      ⟨2583, 2615, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp040_od2_s1_8 :
    pcp040_odBoxOk 2
      ⟨2615, 2647, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp040_od2_s1_9 :
    pcp040_odBoxOk 2
      ⟨2647, 2679, 512, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp040_od2_s1_10 :
    pcp040_odBoxOk 2
      ⟨2679, 2711, 512, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp040_od2_s1_11 :
    pcp040_odBoxOk 2
      ⟨2711, 2743, 512, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp040_od2_s1_12 :
    pcp040_odBoxOk 2
      ⟨2743, 2807, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp040_od2_s1_13 :
    pcp040_odBoxOk 2
      ⟨2807, 2871, 512, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp040_od2_s1_14 :
    pcp040_odBoxOk 2
      ⟨2871, 2935, 512, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp040_od2_s1_15 :
    pcp040_odBoxOk 2
      ⟨2935, 2999, 512, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp040_od2_s1_16 :
    pcp040_odBoxOk 2
      ⟨2999, 3063, 512, 43, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp040_od2_s1_17 :
    pcp040_odBoxOk 2
      ⟨3063, 3127, 512, 43, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp040_od2_s1_18 :
    pcp040_odBoxOk 2
      ⟨3127, 3191, 512, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp040_od2_s1_19 :
    pcp040_odBoxOk 2
      ⟨3191, 3255, 512, 42, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp040_od2_s1_20 :
    pcp040_odBoxOk 2
      ⟨3255, 3319, 512, 42, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp040_od2_s1_21 :
    pcp040_odBoxOk 2
      ⟨3319, 3447, 512, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp040_od2_s1_22 :
    pcp040_odBoxOk 2
      ⟨3447, 3575, 512, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp040_od2_s1_23 :
    pcp040_odBoxOk 2
      ⟨3575, 3703, 512, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp040_od2_s1_24 :
    pcp040_odBoxOk 2
      ⟨3703, 3831, 512, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp040_od2_s1_25 :
    pcp040_odBoxOk 2
      ⟨3831, 3959, 512, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp040_od2_s1_26 :
    pcp040_odBoxOk 2
      ⟨3959, 4087, 512, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp040_od2_s1_27 :
    pcp040_odBoxOk 2
      ⟨4087, 4215, 512, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp040_od2_s1_28 :
    pcp040_odBoxOk 2
      ⟨4215, 4343, 512, 40, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp040_od2_s1_29 :
    pcp040_odBoxOk 2
      ⟨4343, 4471, 512, 40, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp040_od2_s1_30 :
    pcp040_odBoxOk 2
      ⟨4471, 4599, 512, 40, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp040_od2_s1_31 :
    pcp040_odBoxOk 2
      ⟨4599, 4727, 512, 40, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp040_od2_s1_32 :
    pcp040_odBoxOk 2
      ⟨4727, 4855, 512, 39, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp040_od2_s1_33 :
    pcp040_odBoxOk 2
      ⟨4855, 4983, 512, 39, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp040_od2_s1_34 :
    pcp040_odBoxOk 2
      ⟨4983, 5111, 512, 39, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp040_od2_s1_35 :
    pcp040_odBoxOk 2
      ⟨5111, 5367, 512, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp040_od2_s1_36 :
    pcp040_odBoxOk 2
      ⟨5367, 5623, 512, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp040_od2_s1_37 :
    pcp040_odBoxOk 2
      ⟨5623, 5879, 512, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp040_od2_s1_38 :
    pcp040_odBoxOk 2
      ⟨5879, 6135, 512, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp040_od2_s1_39 :
    pcp040_odBoxOk 2
      ⟨6135, 6391, 512, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp040_od2_s1_40 :
    pcp040_odBoxOk 2
      ⟨6391, 6647, 512, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp040_od2_s1_41 :
    pcp040_odBoxOk 2
      ⟨6647, 6903, 512, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp040_od2_s1_42 :
    pcp040_odBoxOk 2
      ⟨6903, 7159, 512, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp040_od2_s1_43 :
    pcp040_odBoxOk 2
      ⟨7159, 7415, 512, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp040_od2_s1_44 :
    pcp040_odBoxOk 2
      ⟨7415, 7671, 512, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp040_od2_s1_45 :
    pcp040_odBoxOk 2
      ⟨7671, 7927, 512, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp040_od2_s1_46 :
    pcp040_odBoxOk 2
      ⟨7927, 8183, 512, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp040_od2_s1_47 :
    pcp040_odBoxOk 2
      ⟨8183, 8439, 512, 33, 4, 1, false⟩ = true := by
  decide +kernel
theorem pcp040_od2_s1_48 :
    pcp040_odBoxOk 2
      ⟨8439, 8951, 512, 32, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp040_od2_s1_49 :
    pcp040_odBoxOk 2
      ⟨8951, 9463, 512, 31, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp040_od2_s1_50 :
    pcp040_odBoxOk 2
      ⟨9463, 9975, 512, 30, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp040_od2_s1_51 :
    pcp040_odBoxOk 2
      ⟨9975, 10487, 512, 29, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp040_od2_s1_52 :
    pcp040_odBoxOk 2
      ⟨10487, 10999, 512, 28, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp040_od2_s1_53 :
    pcp040_odBoxOk 2
      ⟨10999, 11511, 512, 27, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp040_od2_s1_54 :
    pcp040_odBoxOk 2
      ⟨11511, 12023, 512, 26, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp040_od2_s1_55 :
    pcp040_odBoxOk 2
      ⟨12023, 12535, 512, 25, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp040_od2_s1_56 :
    pcp040_odBoxOk 2
      ⟨12535, 13047, 512, 24, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp040_od2_s1_57 :
    pcp040_odBoxOk 2
      ⟨13047, 13559, 512, 23, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp040_od2_s1_58 :
    pcp040_odBoxOk 2
      ⟨13559, 14071, 512, 22, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp040_od2_s1_59 :
    pcp040_odBoxOk 2
      ⟨14071, 15095, 512, 21, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp040_od2_s1_60 :
    pcp040_odBoxOk 2
      ⟨15095, 16119, 512, 19, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp040_od2_s1_61 :
    pcp040_odBoxOk 2
      ⟨16119, 17143, 512, 17, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp040_od2_s1_62 :
    pcp040_odBoxOk 2
      ⟨17143, 18167, 512, 15, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp040_od2_s1_63 :
    pcp040_odBoxOk 2
      ⟨18167, 19191, 512, 13, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp040_od2_s1_64 :
    pcp040_odBoxOk 2
      ⟨19191, 20215, 512, 11, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp040_od2_s1_65 :
    pcp040_odBoxOk 2
      ⟨20215, 21239, 512, 9, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp040_od2_s1_66 :
    pcp040_odBoxOk 2
      ⟨21239, 22263, 512, 7, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp040_od2_s1_67 :
    pcp040_odBoxOk 2
      ⟨22263, 23287, 512, 5, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp040_od2_s1_68 :
    pcp040_odBoxOk 2
      ⟨23287, 24576, 512, 3, 3, 0, false⟩ = true := by
  decide +kernel
def pcp040_od2_s1_boxes : List OddFastBox :=
  [⟨2489, 2491, 512, 50, 14, 1, false⟩, ⟨2491, 2495, 512, 44, 13, 1, false⟩,
   ⟨2495, 2503, 512, 44, 13, 1, false⟩, ⟨2503, 2519, 512, 44, 13, 1, false⟩,
   ⟨2519, 2535, 512, 44, 12, 1, false⟩, ⟨2535, 2551, 512, 44, 11, 1, false⟩,
   ⟨2551, 2583, 512, 44, 13, 1, false⟩, ⟨2583, 2615, 512, 43, 11, 1, false⟩,
   ⟨2615, 2647, 512, 43, 11, 1, false⟩, ⟨2647, 2679, 512, 43, 10, 1, false⟩,
   ⟨2679, 2711, 512, 43, 9, 1, false⟩, ⟨2711, 2743, 512, 43, 9, 1, false⟩,
   ⟨2743, 2807, 512, 43, 12, 1, false⟩, ⟨2807, 2871, 512, 43, 10, 1, false⟩,
   ⟨2871, 2935, 512, 43, 9, 1, false⟩, ⟨2935, 2999, 512, 43, 9, 1, false⟩,
   ⟨2999, 3063, 512, 43, 8, 1, false⟩, ⟨3063, 3127, 512, 43, 8, 1, false⟩,
   ⟨3127, 3191, 512, 42, 8, 1, false⟩, ⟨3191, 3255, 512, 42, 7, 1, false⟩,
   ⟨3255, 3319, 512, 42, 7, 1, false⟩, ⟨3319, 3447, 512, 42, 10, 1, false⟩,
   ⟨3447, 3575, 512, 42, 8, 1, false⟩, ⟨3575, 3703, 512, 42, 8, 1, false⟩,
   ⟨3703, 3831, 512, 41, 7, 1, false⟩, ⟨3831, 3959, 512, 41, 7, 1, false⟩,
   ⟨3959, 4087, 512, 41, 7, 1, false⟩, ⟨4087, 4215, 512, 41, 7, 1, false⟩,
   ⟨4215, 4343, 512, 40, 6, 1, false⟩, ⟨4343, 4471, 512, 40, 6, 1, false⟩,
   ⟨4471, 4599, 512, 40, 6, 1, false⟩, ⟨4599, 4727, 512, 40, 6, 1, false⟩,
   ⟨4727, 4855, 512, 39, 5, 1, false⟩, ⟨4855, 4983, 512, 39, 5, 1, false⟩,
   ⟨4983, 5111, 512, 39, 5, 1, false⟩, ⟨5111, 5367, 512, 39, 8, 1, false⟩,
   ⟨5367, 5623, 512, 38, 7, 1, false⟩, ⟨5623, 5879, 512, 38, 6, 1, false⟩,
   ⟨5879, 6135, 512, 37, 6, 1, false⟩, ⟨6135, 6391, 512, 37, 6, 1, false⟩,
   ⟨6391, 6647, 512, 36, 5, 1, false⟩, ⟨6647, 6903, 512, 36, 5, 1, false⟩,
   ⟨6903, 7159, 512, 35, 5, 1, false⟩, ⟨7159, 7415, 512, 35, 5, 1, false⟩,
   ⟨7415, 7671, 512, 34, 5, 1, false⟩, ⟨7671, 7927, 512, 34, 5, 1, false⟩,
   ⟨7927, 8183, 512, 33, 5, 1, false⟩, ⟨8183, 8439, 512, 33, 4, 1, false⟩,
   ⟨8439, 8951, 512, 32, 7, 1, false⟩, ⟨8951, 9463, 512, 31, 6, 1, false⟩,
   ⟨9463, 9975, 512, 30, 5, 1, false⟩, ⟨9975, 10487, 512, 29, 7, 0, false⟩,
   ⟨10487, 10999, 512, 28, 5, 0, false⟩, ⟨10999, 11511, 512, 27, 5, 0, false⟩,
   ⟨11511, 12023, 512, 26, 5, 0, false⟩, ⟨12023, 12535, 512, 25, 5, 0, false⟩,
   ⟨12535, 13047, 512, 24, 4, 0, false⟩, ⟨13047, 13559, 512, 23, 4, 0, false⟩,
   ⟨13559, 14071, 512, 22, 4, 0, false⟩, ⟨14071, 15095, 512, 21, 6, 1, false⟩,
   ⟨15095, 16119, 512, 19, 6, 0, false⟩, ⟨16119, 17143, 512, 17, 5, 0, false⟩,
   ⟨17143, 18167, 512, 15, 5, 0, false⟩, ⟨18167, 19191, 512, 13, 5, 0, false⟩,
   ⟨19191, 20215, 512, 11, 5, 0, false⟩, ⟨20215, 21239, 512, 9, 4, 0, false⟩,
   ⟨21239, 22263, 512, 7, 4, 0, false⟩, ⟨22263, 23287, 512, 5, 4, 0, false⟩,
   ⟨23287, 24576, 512, 3, 3, 0, false⟩]
theorem pcp040_od2_s1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp040_pPos pcp040_pNeg pcp040_pPosCol pcp040_pNegCol
      1027 1030 2525 2545 2000 2 48 1 24576 512 2489 512 pcp040_od2_s1_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp040_od2_s1_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od2_s1_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od2_s1_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od2_s1_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od2_s1_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od2_s1_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od2_s1_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od2_s1_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od2_s1_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od2_s1_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od2_s1_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od2_s1_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od2_s1_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od2_s1_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od2_s1_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od2_s1_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od2_s1_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od2_s1_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od2_s1_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od2_s1_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od2_s1_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od2_s1_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od2_s1_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od2_s1_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od2_s1_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od2_s1_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od2_s1_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od2_s1_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od2_s1_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od2_s1_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od2_s1_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od2_s1_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od2_s1_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od2_s1_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od2_s1_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od2_s1_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od2_s1_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od2_s1_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od2_s1_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od2_s1_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od2_s1_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od2_s1_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od2_s1_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od2_s1_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od2_s1_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od2_s1_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od2_s1_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od2_s1_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od2_s1_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od2_s1_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od2_s1_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od2_s1_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od2_s1_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od2_s1_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od2_s1_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od2_s1_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od2_s1_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od2_s1_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od2_s1_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od2_s1_59 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od2_s1_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od2_s1_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od2_s1_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od2_s1_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od2_s1_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od2_s1_65 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od2_s1_66 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od2_s1_67 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od2_s1_68 <|
  checkOddSegFast_nil (by decide)

theorem pcp040_od2_s1 :
    OnRect 1027 1030 2525 2545 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp040_alpha 48 1 2
        2489 512 24576 512) :=
  pcp040_oddSeg 2 2489 512 (by decide) 24576 512 (by decide)
    pcp040_od2_s1_boxes rfl pcp040_od2_s1_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
