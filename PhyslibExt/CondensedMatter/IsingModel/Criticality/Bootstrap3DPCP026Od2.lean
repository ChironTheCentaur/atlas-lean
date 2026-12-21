/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP026Core

/-!
# Parent Odd Continuum Chunk 2 for `[1027/2000,103/200]x[51/40,257/200]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp026_od2_s0_0 :
    pcp026_odBoxOk 2
      ⟨48, 49, 16, 45, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp026_od2_s0_1 :
    pcp026_odBoxOk 2
      ⟨49, 50, 16, 45, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp026_od2_s0_2 :
    pcp026_odBoxOk 2
      ⟨50, 51, 16, 45, 13, 4, true⟩ = true := by
  decide +kernel
theorem pcp026_od2_s0_3 :
    pcp026_odBoxOk 2
      ⟨102, 103, 32, 45, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp026_od2_s0_4 :
    pcp026_odBoxOk 2
      ⟨206, 207, 64, 45, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp026_od2_s0_5 :
    pcp026_odBoxOk 2
      ⟨207, 208, 64, 45, 15, 4, true⟩ = true := by
  decide +kernel
theorem pcp026_od2_s0_6 :
    pcp026_odBoxOk 2
      ⟨1664, 1665, 512, 51, 15, 4, true⟩ = true := by
  decide +kernel
def pcp026_od2_s0_boxes : List OddFastBox :=
  [⟨48, 49, 16, 45, 11, 1, true⟩, ⟨49, 50, 16, 45, 12, 1, true⟩, ⟨50, 51, 16, 45, 13, 4, true⟩,
   ⟨102, 103, 32, 45, 13, 1, true⟩, ⟨206, 207, 64, 45, 13, 1, true⟩,
   ⟨207, 208, 64, 45, 15, 4, true⟩, ⟨1664, 1665, 512, 51, 15, 4, true⟩]
theorem pcp026_od2_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp026_pPos pcp026_pNeg pcp026_pPosCol pcp026_pNegCol
      1027 1030 2550 2570 2000 2 48 1 1665 512 48 16 pcp026_od2_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp026_od2_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od2_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od2_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od2_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od2_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od2_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od2_s0_6 <|
  checkOddSegFast_nil (by decide)

theorem pcp026_od2_s0 :
    OnRect 1027 1030 2550 2570 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp026_alpha 48 1 2
        48 16 1665 512) :=
  pcp026_oddSeg 2 48 16 (by decide) 1665 512 (by decide)
    pcp026_od2_s0_boxes rfl pcp026_od2_s0_ok

theorem pcp026_od2_s1_0 :
    pcp026_odBoxOk 2
      ⟨2521, 2523, 512, 50, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp026_od2_s1_1 :
    pcp026_odBoxOk 2
      ⟨2523, 2527, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp026_od2_s1_2 :
    pcp026_odBoxOk 2
      ⟨2527, 2535, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp026_od2_s1_3 :
    pcp026_odBoxOk 2
      ⟨2535, 2551, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp026_od2_s1_4 :
    pcp026_odBoxOk 2
      ⟨2551, 2567, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp026_od2_s1_5 :
    pcp026_odBoxOk 2
      ⟨2567, 2599, 512, 43, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp026_od2_s1_6 :
    pcp026_odBoxOk 2
      ⟨2599, 2631, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp026_od2_s1_7 :
    pcp026_odBoxOk 2
      ⟨2631, 2663, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp026_od2_s1_8 :
    pcp026_odBoxOk 2
      ⟨2663, 2695, 512, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp026_od2_s1_9 :
    pcp026_odBoxOk 2
      ⟨2695, 2727, 512, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp026_od2_s1_10 :
    pcp026_odBoxOk 2
      ⟨2727, 2759, 512, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp026_od2_s1_11 :
    pcp026_odBoxOk 2
      ⟨2759, 2791, 512, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp026_od2_s1_12 :
    pcp026_odBoxOk 2
      ⟨2791, 2855, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp026_od2_s1_13 :
    pcp026_odBoxOk 2
      ⟨2855, 2919, 512, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp026_od2_s1_14 :
    pcp026_odBoxOk 2
      ⟨2919, 2983, 512, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp026_od2_s1_15 :
    pcp026_odBoxOk 2
      ⟨2983, 3047, 512, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp026_od2_s1_16 :
    pcp026_odBoxOk 2
      ⟨3047, 3111, 512, 43, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp026_od2_s1_17 :
    pcp026_odBoxOk 2
      ⟨3111, 3175, 512, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp026_od2_s1_18 :
    pcp026_odBoxOk 2
      ⟨3175, 3239, 512, 42, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp026_od2_s1_19 :
    pcp026_odBoxOk 2
      ⟨3239, 3303, 512, 42, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp026_od2_s1_20 :
    pcp026_odBoxOk 2
      ⟨3303, 3367, 512, 42, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp026_od2_s1_21 :
    pcp026_odBoxOk 2
      ⟨3367, 3495, 512, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp026_od2_s1_22 :
    pcp026_odBoxOk 2
      ⟨3495, 3623, 512, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp026_od2_s1_23 :
    pcp026_odBoxOk 2
      ⟨3623, 3751, 512, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp026_od2_s1_24 :
    pcp026_odBoxOk 2
      ⟨3751, 3879, 512, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp026_od2_s1_25 :
    pcp026_odBoxOk 2
      ⟨3879, 4007, 512, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp026_od2_s1_26 :
    pcp026_odBoxOk 2
      ⟨4007, 4135, 512, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp026_od2_s1_27 :
    pcp026_odBoxOk 2
      ⟨4135, 4263, 512, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp026_od2_s1_28 :
    pcp026_odBoxOk 2
      ⟨4263, 4391, 512, 40, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp026_od2_s1_29 :
    pcp026_odBoxOk 2
      ⟨4391, 4519, 512, 40, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp026_od2_s1_30 :
    pcp026_odBoxOk 2
      ⟨4519, 4647, 512, 40, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp026_od2_s1_31 :
    pcp026_odBoxOk 2
      ⟨4647, 4775, 512, 39, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp026_od2_s1_32 :
    pcp026_odBoxOk 2
      ⟨4775, 4903, 512, 39, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp026_od2_s1_33 :
    pcp026_odBoxOk 2
      ⟨4903, 5031, 512, 39, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp026_od2_s1_34 :
    pcp026_odBoxOk 2
      ⟨5031, 5287, 512, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp026_od2_s1_35 :
    pcp026_odBoxOk 2
      ⟨5287, 5543, 512, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp026_od2_s1_36 :
    pcp026_odBoxOk 2
      ⟨5543, 5799, 512, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp026_od2_s1_37 :
    pcp026_odBoxOk 2
      ⟨5799, 6055, 512, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp026_od2_s1_38 :
    pcp026_odBoxOk 2
      ⟨6055, 6311, 512, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp026_od2_s1_39 :
    pcp026_odBoxOk 2
      ⟨6311, 6567, 512, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp026_od2_s1_40 :
    pcp026_odBoxOk 2
      ⟨6567, 6823, 512, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp026_od2_s1_41 :
    pcp026_odBoxOk 2
      ⟨6823, 7079, 512, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp026_od2_s1_42 :
    pcp026_odBoxOk 2
      ⟨7079, 7335, 512, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp026_od2_s1_43 :
    pcp026_odBoxOk 2
      ⟨7335, 7591, 512, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp026_od2_s1_44 :
    pcp026_odBoxOk 2
      ⟨7591, 7847, 512, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp026_od2_s1_45 :
    pcp026_odBoxOk 2
      ⟨7847, 8103, 512, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp026_od2_s1_46 :
    pcp026_odBoxOk 2
      ⟨8103, 8359, 512, 33, 4, 1, false⟩ = true := by
  decide +kernel
theorem pcp026_od2_s1_47 :
    pcp026_odBoxOk 2
      ⟨8359, 8871, 512, 32, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp026_od2_s1_48 :
    pcp026_odBoxOk 2
      ⟨8871, 9383, 512, 31, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp026_od2_s1_49 :
    pcp026_odBoxOk 2
      ⟨9383, 9895, 512, 30, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp026_od2_s1_50 :
    pcp026_odBoxOk 2
      ⟨9895, 10407, 512, 29, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp026_od2_s1_51 :
    pcp026_odBoxOk 2
      ⟨10407, 10919, 512, 28, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp026_od2_s1_52 :
    pcp026_odBoxOk 2
      ⟨10919, 11431, 512, 27, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp026_od2_s1_53 :
    pcp026_odBoxOk 2
      ⟨11431, 11943, 512, 26, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp026_od2_s1_54 :
    pcp026_odBoxOk 2
      ⟨11943, 12455, 512, 25, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp026_od2_s1_55 :
    pcp026_odBoxOk 2
      ⟨12455, 12967, 512, 24, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp026_od2_s1_56 :
    pcp026_odBoxOk 2
      ⟨12967, 13479, 512, 23, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp026_od2_s1_57 :
    pcp026_odBoxOk 2
      ⟨13479, 13991, 512, 22, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp026_od2_s1_58 :
    pcp026_odBoxOk 2
      ⟨13991, 15015, 512, 21, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp026_od2_s1_59 :
    pcp026_odBoxOk 2
      ⟨15015, 16039, 512, 19, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp026_od2_s1_60 :
    pcp026_odBoxOk 2
      ⟨16039, 17063, 512, 17, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp026_od2_s1_61 :
    pcp026_odBoxOk 2
      ⟨17063, 18087, 512, 15, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp026_od2_s1_62 :
    pcp026_odBoxOk 2
      ⟨18087, 19111, 512, 13, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp026_od2_s1_63 :
    pcp026_odBoxOk 2
      ⟨19111, 20135, 512, 11, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp026_od2_s1_64 :
    pcp026_odBoxOk 2
      ⟨20135, 21159, 512, 9, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp026_od2_s1_65 :
    pcp026_odBoxOk 2
      ⟨21159, 22183, 512, 7, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp026_od2_s1_66 :
    pcp026_odBoxOk 2
      ⟨22183, 23207, 512, 5, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp026_od2_s1_67 :
    pcp026_odBoxOk 2
      ⟨23207, 24576, 512, 3, 3, 0, false⟩ = true := by
  decide +kernel
def pcp026_od2_s1_boxes : List OddFastBox :=
  [⟨2521, 2523, 512, 50, 13, 1, false⟩, ⟨2523, 2527, 512, 44, 13, 1, false⟩,
   ⟨2527, 2535, 512, 44, 12, 1, false⟩, ⟨2535, 2551, 512, 44, 12, 1, false⟩,
   ⟨2551, 2567, 512, 44, 11, 1, false⟩, ⟨2567, 2599, 512, 43, 14, 1, false⟩,
   ⟨2599, 2631, 512, 43, 11, 1, false⟩, ⟨2631, 2663, 512, 43, 11, 1, false⟩,
   ⟨2663, 2695, 512, 43, 10, 1, false⟩, ⟨2695, 2727, 512, 43, 9, 1, false⟩,
   ⟨2727, 2759, 512, 43, 9, 1, false⟩, ⟨2759, 2791, 512, 43, 9, 1, false⟩,
   ⟨2791, 2855, 512, 43, 11, 1, false⟩, ⟨2855, 2919, 512, 43, 9, 1, false⟩,
   ⟨2919, 2983, 512, 43, 9, 1, false⟩, ⟨2983, 3047, 512, 43, 9, 1, false⟩,
   ⟨3047, 3111, 512, 43, 8, 1, false⟩, ⟨3111, 3175, 512, 42, 8, 1, false⟩,
   ⟨3175, 3239, 512, 42, 7, 1, false⟩, ⟨3239, 3303, 512, 42, 7, 1, false⟩,
   ⟨3303, 3367, 512, 42, 7, 1, false⟩, ⟨3367, 3495, 512, 42, 9, 1, false⟩,
   ⟨3495, 3623, 512, 42, 8, 1, false⟩, ⟨3623, 3751, 512, 41, 8, 1, false⟩,
   ⟨3751, 3879, 512, 41, 7, 1, false⟩, ⟨3879, 4007, 512, 41, 7, 1, false⟩,
   ⟨4007, 4135, 512, 41, 7, 1, false⟩, ⟨4135, 4263, 512, 40, 7, 1, false⟩,
   ⟨4263, 4391, 512, 40, 6, 1, false⟩, ⟨4391, 4519, 512, 40, 6, 1, false⟩,
   ⟨4519, 4647, 512, 40, 6, 1, false⟩, ⟨4647, 4775, 512, 39, 5, 1, false⟩,
   ⟨4775, 4903, 512, 39, 5, 1, false⟩, ⟨4903, 5031, 512, 39, 5, 1, false⟩,
   ⟨5031, 5287, 512, 39, 9, 1, false⟩, ⟨5287, 5543, 512, 38, 7, 1, false⟩,
   ⟨5543, 5799, 512, 38, 7, 1, false⟩, ⟨5799, 6055, 512, 37, 6, 1, false⟩,
   ⟨6055, 6311, 512, 37, 6, 1, false⟩, ⟨6311, 6567, 512, 36, 5, 1, false⟩,
   ⟨6567, 6823, 512, 36, 5, 1, false⟩, ⟨6823, 7079, 512, 35, 5, 1, false⟩,
   ⟨7079, 7335, 512, 35, 5, 1, false⟩, ⟨7335, 7591, 512, 34, 5, 1, false⟩,
   ⟨7591, 7847, 512, 34, 5, 1, false⟩, ⟨7847, 8103, 512, 33, 5, 1, false⟩,
   ⟨8103, 8359, 512, 33, 4, 1, false⟩, ⟨8359, 8871, 512, 32, 7, 1, false⟩,
   ⟨8871, 9383, 512, 31, 6, 1, false⟩, ⟨9383, 9895, 512, 30, 5, 1, false⟩,
   ⟨9895, 10407, 512, 29, 5, 1, false⟩, ⟨10407, 10919, 512, 28, 6, 0, false⟩,
   ⟨10919, 11431, 512, 27, 5, 0, false⟩, ⟨11431, 11943, 512, 26, 5, 0, false⟩,
   ⟨11943, 12455, 512, 25, 5, 0, false⟩, ⟨12455, 12967, 512, 24, 4, 0, false⟩,
   ⟨12967, 13479, 512, 23, 4, 0, false⟩, ⟨13479, 13991, 512, 22, 4, 0, false⟩,
   ⟨13991, 15015, 512, 21, 7, 1, false⟩, ⟨15015, 16039, 512, 19, 6, 0, false⟩,
   ⟨16039, 17063, 512, 17, 5, 0, false⟩, ⟨17063, 18087, 512, 15, 5, 0, false⟩,
   ⟨18087, 19111, 512, 13, 5, 0, false⟩, ⟨19111, 20135, 512, 11, 5, 0, false⟩,
   ⟨20135, 21159, 512, 9, 4, 0, false⟩, ⟨21159, 22183, 512, 7, 4, 0, false⟩,
   ⟨22183, 23207, 512, 5, 4, 0, false⟩, ⟨23207, 24576, 512, 3, 3, 0, false⟩]
theorem pcp026_od2_s1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp026_pPos pcp026_pNeg pcp026_pPosCol pcp026_pNegCol
      1027 1030 2550 2570 2000 2 48 1 24576 512 2521 512 pcp026_od2_s1_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp026_od2_s1_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od2_s1_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od2_s1_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od2_s1_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od2_s1_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od2_s1_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od2_s1_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od2_s1_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od2_s1_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od2_s1_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od2_s1_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od2_s1_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od2_s1_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od2_s1_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od2_s1_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od2_s1_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od2_s1_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od2_s1_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od2_s1_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od2_s1_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od2_s1_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od2_s1_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od2_s1_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od2_s1_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od2_s1_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od2_s1_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od2_s1_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od2_s1_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od2_s1_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od2_s1_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od2_s1_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od2_s1_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od2_s1_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od2_s1_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od2_s1_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od2_s1_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od2_s1_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od2_s1_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od2_s1_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od2_s1_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od2_s1_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od2_s1_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od2_s1_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od2_s1_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od2_s1_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od2_s1_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od2_s1_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od2_s1_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od2_s1_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od2_s1_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od2_s1_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od2_s1_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od2_s1_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od2_s1_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od2_s1_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od2_s1_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od2_s1_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od2_s1_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od2_s1_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od2_s1_59 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od2_s1_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od2_s1_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od2_s1_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od2_s1_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od2_s1_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od2_s1_65 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od2_s1_66 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od2_s1_67 <|
  checkOddSegFast_nil (by decide)

theorem pcp026_od2_s1 :
    OnRect 1027 1030 2550 2570 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp026_alpha 48 1 2
        2521 512 24576 512) :=
  pcp026_oddSeg 2 2521 512 (by decide) 24576 512 (by decide)
    pcp026_od2_s1_boxes rfl pcp026_od2_s1_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
