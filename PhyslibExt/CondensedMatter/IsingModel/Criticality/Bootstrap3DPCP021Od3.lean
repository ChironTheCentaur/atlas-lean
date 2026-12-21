/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP021Core

/-!
# Parent Odd Continuum Chunk 3 for `[103/200,517/1000]x[1377/1000,2759/2000]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp021_od3_s0_0 :
    pcp021_odBoxOk 3
      ⟨257, 258, 64, 44, 15, 1, true⟩ = true := by
  decide +kernel
theorem pcp021_od3_s0_1 :
    pcp021_odBoxOk 3
      ⟨129, 130, 32, 44, 15, 4, true⟩ = true := by
  decide +kernel
theorem pcp021_od3_s0_2 :
    pcp021_odBoxOk 3
      ⟨130, 131, 32, 44, 14, 1, true⟩ = true := by
  decide +kernel
theorem pcp021_od3_s0_3 :
    pcp021_odBoxOk 3
      ⟨131, 132, 32, 44, 14, 1, true⟩ = true := by
  decide +kernel
theorem pcp021_od3_s0_4 :
    pcp021_odBoxOk 3
      ⟨132, 133, 32, 44, 14, 1, true⟩ = true := by
  decide +kernel
theorem pcp021_od3_s0_5 :
    pcp021_odBoxOk 3
      ⟨133, 134, 32, 44, 14, 1, true⟩ = true := by
  decide +kernel
theorem pcp021_od3_s0_6 :
    pcp021_odBoxOk 3
      ⟨134, 135, 32, 44, 14, 1, true⟩ = true := by
  decide +kernel
theorem pcp021_od3_s0_7 :
    pcp021_odBoxOk 3
      ⟨135, 136, 32, 44, 15, 1, true⟩ = true := by
  decide +kernel
theorem pcp021_od3_s0_8 :
    pcp021_odBoxOk 3
      ⟨136, 137, 32, 44, 15, 4, true⟩ = true := by
  decide +kernel
theorem pcp021_od3_s0_9 :
    pcp021_odBoxOk 3
      ⟨274, 275, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp021_od3_s0_10 :
    pcp021_odBoxOk 3
      ⟨275, 276, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
theorem pcp021_od3_s0_11 :
    pcp021_odBoxOk 3
      ⟨276, 277, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
theorem pcp021_od3_s0_12 :
    pcp021_odBoxOk 3
      ⟨277, 278, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
theorem pcp021_od3_s0_13 :
    pcp021_odBoxOk 3
      ⟨278, 279, 64, 44, 16, 1, true⟩ = true := by
  decide +kernel
theorem pcp021_od3_s0_14 :
    pcp021_odBoxOk 3
      ⟨279, 280, 64, 44, 15, 4, true⟩ = true := by
  decide +kernel
theorem pcp021_od3_s0_15 :
    pcp021_odBoxOk 3
      ⟨560, 561, 128, 44, 14, 4, true⟩ = true := by
  decide +kernel
theorem pcp021_od3_s0_16 :
    pcp021_odBoxOk 3
      ⟨561, 562, 128, 44, 15, 4, true⟩ = true := by
  decide +kernel
theorem pcp021_od3_s0_17 :
    pcp021_odBoxOk 3
      ⟨1124, 1125, 256, 50, 15, 4, true⟩ = true := by
  decide +kernel
theorem pcp021_od3_s0_18 :
    pcp021_odBoxOk 3
      ⟨1125, 1126, 256, 50, 16, 4, true⟩ = true := by
  decide +kernel
theorem pcp021_od3_s0_19 :
    pcp021_odBoxOk 3
      ⟨4504, 4505, 1024, 50, 17, 4, true⟩ = true := by
  decide +kernel
def pcp021_od3_s0_boxes : List OddFastBox :=
  [⟨257, 258, 64, 44, 15, 1, true⟩, ⟨129, 130, 32, 44, 15, 4, true⟩,
   ⟨130, 131, 32, 44, 14, 1, true⟩, ⟨131, 132, 32, 44, 14, 1, true⟩,
   ⟨132, 133, 32, 44, 14, 1, true⟩, ⟨133, 134, 32, 44, 14, 1, true⟩,
   ⟨134, 135, 32, 44, 14, 1, true⟩, ⟨135, 136, 32, 44, 15, 1, true⟩,
   ⟨136, 137, 32, 44, 15, 4, true⟩, ⟨274, 275, 64, 44, 13, 1, true⟩,
   ⟨275, 276, 64, 44, 14, 1, true⟩, ⟨276, 277, 64, 44, 14, 1, true⟩,
   ⟨277, 278, 64, 44, 14, 1, true⟩, ⟨278, 279, 64, 44, 16, 1, true⟩,
   ⟨279, 280, 64, 44, 15, 4, true⟩, ⟨560, 561, 128, 44, 14, 4, true⟩,
   ⟨561, 562, 128, 44, 15, 4, true⟩, ⟨1124, 1125, 256, 50, 15, 4, true⟩,
   ⟨1125, 1126, 256, 50, 16, 4, true⟩, ⟨4504, 4505, 1024, 50, 17, 4, true⟩]
theorem pcp021_od3_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp021_pPos pcp021_pNeg pcp021_pPosCol pcp021_pNegCol
      1030 1034 2754 2759 2000 3 48 1 4505 1024 257 64 pcp021_od3_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp021_od3_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od3_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od3_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od3_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od3_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od3_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od3_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od3_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od3_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od3_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od3_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od3_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od3_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od3_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od3_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od3_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od3_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od3_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od3_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od3_s0_19 <|
  checkOddSegFast_nil (by decide)

theorem pcp021_od3_s0 :
    OnRect 1030 1034 2754 2759 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp021_alpha 48 1 3
        257 64 4505 1024) :=
  pcp021_oddSeg 3 257 64 (by decide) 4505 1024 (by decide)
    pcp021_od3_s0_boxes rfl pcp021_od3_s0_ok

theorem pcp021_od3_s1_0 :
    pcp021_odBoxOk 3
      ⟨5273, 5275, 1024, 49, 16, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od3_s1_1 :
    pcp021_odBoxOk 3
      ⟨5275, 5279, 1024, 49, 16, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od3_s1_2 :
    pcp021_odBoxOk 3
      ⟨5279, 5287, 1024, 43, 18, 2, false⟩ = true := by
  decide +kernel
theorem pcp021_od3_s1_3 :
    pcp021_odBoxOk 3
      ⟨5287, 5295, 1024, 43, 16, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od3_s1_4 :
    pcp021_odBoxOk 3
      ⟨5295, 5303, 1024, 43, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od3_s1_5 :
    pcp021_odBoxOk 3
      ⟨5303, 5311, 1024, 43, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od3_s1_6 :
    pcp021_odBoxOk 3
      ⟨5311, 5319, 1024, 43, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od3_s1_7 :
    pcp021_odBoxOk 3
      ⟨5319, 5327, 1024, 43, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od3_s1_8 :
    pcp021_odBoxOk 3
      ⟨5327, 5335, 1024, 43, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od3_s1_9 :
    pcp021_odBoxOk 3
      ⟨5335, 5343, 1024, 43, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od3_s1_10 :
    pcp021_odBoxOk 3
      ⟨5343, 5359, 1024, 43, 16, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od3_s1_11 :
    pcp021_odBoxOk 3
      ⟨5359, 5375, 1024, 43, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od3_s1_12 :
    pcp021_odBoxOk 3
      ⟨5375, 5391, 1024, 43, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od3_s1_13 :
    pcp021_odBoxOk 3
      ⟨5391, 5407, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od3_s1_14 :
    pcp021_odBoxOk 3
      ⟨5407, 5423, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od3_s1_15 :
    pcp021_odBoxOk 3
      ⟨5423, 5439, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od3_s1_16 :
    pcp021_odBoxOk 3
      ⟨5439, 5455, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od3_s1_17 :
    pcp021_odBoxOk 3
      ⟨5455, 5471, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od3_s1_18 :
    pcp021_odBoxOk 3
      ⟨5471, 5487, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od3_s1_19 :
    pcp021_odBoxOk 3
      ⟨5487, 5503, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od3_s1_20 :
    pcp021_odBoxOk 3
      ⟨5503, 5519, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od3_s1_21 :
    pcp021_odBoxOk 3
      ⟨5519, 5551, 1024, 43, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od3_s1_22 :
    pcp021_odBoxOk 3
      ⟨5551, 5583, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od3_s1_23 :
    pcp021_odBoxOk 3
      ⟨5583, 5615, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od3_s1_24 :
    pcp021_odBoxOk 3
      ⟨5615, 5647, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od3_s1_25 :
    pcp021_odBoxOk 3
      ⟨5647, 5679, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od3_s1_26 :
    pcp021_odBoxOk 3
      ⟨5679, 5711, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od3_s1_27 :
    pcp021_odBoxOk 3
      ⟨5711, 5743, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od3_s1_28 :
    pcp021_odBoxOk 3
      ⟨5743, 5775, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od3_s1_29 :
    pcp021_odBoxOk 3
      ⟨5775, 5807, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od3_s1_30 :
    pcp021_odBoxOk 3
      ⟨5807, 5839, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od3_s1_31 :
    pcp021_odBoxOk 3
      ⟨5839, 5871, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od3_s1_32 :
    pcp021_odBoxOk 3
      ⟨5871, 5903, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od3_s1_33 :
    pcp021_odBoxOk 3
      ⟨5903, 5967, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od3_s1_34 :
    pcp021_odBoxOk 3
      ⟨5967, 6031, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od3_s1_35 :
    pcp021_odBoxOk 3
      ⟨6031, 6095, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od3_s1_36 :
    pcp021_odBoxOk 3
      ⟨6095, 6159, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od3_s1_37 :
    pcp021_odBoxOk 3
      ⟨6159, 6223, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od3_s1_38 :
    pcp021_odBoxOk 3
      ⟨6223, 6287, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od3_s1_39 :
    pcp021_odBoxOk 3
      ⟨6287, 6351, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od3_s1_40 :
    pcp021_odBoxOk 3
      ⟨6351, 6415, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od3_s1_41 :
    pcp021_odBoxOk 3
      ⟨6415, 6479, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od3_s1_42 :
    pcp021_odBoxOk 3
      ⟨6479, 6543, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od3_s1_43 :
    pcp021_odBoxOk 3
      ⟨6543, 6607, 1024, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od3_s1_44 :
    pcp021_odBoxOk 3
      ⟨6607, 6671, 1024, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od3_s1_45 :
    pcp021_odBoxOk 3
      ⟨6671, 6799, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od3_s1_46 :
    pcp021_odBoxOk 3
      ⟨6799, 6927, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od3_s1_47 :
    pcp021_odBoxOk 3
      ⟨6927, 7055, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od3_s1_48 :
    pcp021_odBoxOk 3
      ⟨7055, 7183, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od3_s1_49 :
    pcp021_odBoxOk 3
      ⟨7183, 7311, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od3_s1_50 :
    pcp021_odBoxOk 3
      ⟨7311, 7439, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od3_s1_51 :
    pcp021_odBoxOk 3
      ⟨7439, 7567, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od3_s1_52 :
    pcp021_odBoxOk 3
      ⟨7567, 7695, 1024, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od3_s1_53 :
    pcp021_odBoxOk 3
      ⟨7695, 7823, 1024, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od3_s1_54 :
    pcp021_odBoxOk 3
      ⟨7823, 7951, 1024, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od3_s1_55 :
    pcp021_odBoxOk 3
      ⟨7951, 8079, 1024, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od3_s1_56 :
    pcp021_odBoxOk 3
      ⟨8079, 8207, 1024, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od3_s1_57 :
    pcp021_odBoxOk 3
      ⟨8207, 8335, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od3_s1_58 :
    pcp021_odBoxOk 3
      ⟨8335, 8463, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od3_s1_59 :
    pcp021_odBoxOk 3
      ⟨8463, 8591, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od3_s1_60 :
    pcp021_odBoxOk 3
      ⟨8591, 8719, 1024, 40, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od3_s1_61 :
    pcp021_odBoxOk 3
      ⟨8719, 8847, 1024, 40, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od3_s1_62 :
    pcp021_odBoxOk 3
      ⟨8847, 8975, 1024, 40, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od3_s1_63 :
    pcp021_odBoxOk 3
      ⟨8975, 9103, 1024, 40, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od3_s1_64 :
    pcp021_odBoxOk 3
      ⟨9103, 9359, 1024, 40, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od3_s1_65 :
    pcp021_odBoxOk 3
      ⟨9359, 9615, 1024, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od3_s1_66 :
    pcp021_odBoxOk 3
      ⟨9615, 9871, 1024, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od3_s1_67 :
    pcp021_odBoxOk 3
      ⟨9871, 10127, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od3_s1_68 :
    pcp021_odBoxOk 3
      ⟨10127, 10383, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od3_s1_69 :
    pcp021_odBoxOk 3
      ⟨10383, 10639, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od3_s1_70 :
    pcp021_odBoxOk 3
      ⟨10639, 10895, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od3_s1_71 :
    pcp021_odBoxOk 3
      ⟨10895, 11151, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od3_s1_72 :
    pcp021_odBoxOk 3
      ⟨11151, 11407, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od3_s1_73 :
    pcp021_odBoxOk 3
      ⟨11407, 11663, 1024, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od3_s1_74 :
    pcp021_odBoxOk 3
      ⟨11663, 11919, 1024, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od3_s1_75 :
    pcp021_odBoxOk 3
      ⟨11919, 12175, 1024, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od3_s1_76 :
    pcp021_odBoxOk 3
      ⟨12175, 12431, 1024, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od3_s1_77 :
    pcp021_odBoxOk 3
      ⟨12431, 12687, 1024, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od3_s1_78 :
    pcp021_odBoxOk 3
      ⟨12687, 12943, 1024, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od3_s1_79 :
    pcp021_odBoxOk 3
      ⟨12943, 13199, 1024, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od3_s1_80 :
    pcp021_odBoxOk 3
      ⟨13199, 13455, 1024, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od3_s1_81 :
    pcp021_odBoxOk 3
      ⟨13455, 13711, 1024, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od3_s1_82 :
    pcp021_odBoxOk 3
      ⟨13711, 13967, 1024, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od3_s1_83 :
    pcp021_odBoxOk 3
      ⟨13967, 14223, 1024, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od3_s1_84 :
    pcp021_odBoxOk 3
      ⟨14223, 14479, 1024, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od3_s1_85 :
    pcp021_odBoxOk 3
      ⟨14479, 14735, 1024, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od3_s1_86 :
    pcp021_odBoxOk 3
      ⟨14735, 14991, 1024, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od3_s1_87 :
    pcp021_odBoxOk 3
      ⟨14991, 15247, 1024, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od3_s1_88 :
    pcp021_odBoxOk 3
      ⟨15247, 15503, 1024, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od3_s1_89 :
    pcp021_odBoxOk 3
      ⟨15503, 15759, 1024, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od3_s1_90 :
    pcp021_odBoxOk 3
      ⟨15759, 16015, 1024, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od3_s1_91 :
    pcp021_odBoxOk 3
      ⟨16015, 16271, 1024, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od3_s1_92 :
    pcp021_odBoxOk 3
      ⟨16271, 16783, 1024, 33, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od3_s1_93 :
    pcp021_odBoxOk 3
      ⟨16783, 17295, 1024, 32, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od3_s1_94 :
    pcp021_odBoxOk 3
      ⟨17295, 17807, 1024, 32, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od3_s1_95 :
    pcp021_odBoxOk 3
      ⟨17807, 18319, 1024, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od3_s1_96 :
    pcp021_odBoxOk 3
      ⟨18319, 18831, 1024, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od3_s1_97 :
    pcp021_odBoxOk 3
      ⟨18831, 19343, 1024, 30, 9, 0, false⟩ = true := by
  decide +kernel
theorem pcp021_od3_s1_98 :
    pcp021_odBoxOk 3
      ⟨19343, 19855, 1024, 30, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp021_od3_s1_99 :
    pcp021_odBoxOk 3
      ⟨19855, 20367, 1024, 29, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp021_od3_s1_100 :
    pcp021_odBoxOk 3
      ⟨20367, 20879, 1024, 29, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp021_od3_s1_101 :
    pcp021_odBoxOk 3
      ⟨20879, 21391, 1024, 28, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp021_od3_s1_102 :
    pcp021_odBoxOk 3
      ⟨21391, 21903, 1024, 28, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp021_od3_s1_103 :
    pcp021_odBoxOk 3
      ⟨21903, 22415, 1024, 27, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp021_od3_s1_104 :
    pcp021_odBoxOk 3
      ⟨22415, 22927, 1024, 27, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp021_od3_s1_105 :
    pcp021_odBoxOk 3
      ⟨22927, 23439, 1024, 26, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp021_od3_s1_106 :
    pcp021_odBoxOk 3
      ⟨23439, 24463, 1024, 26, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od3_s1_107 :
    pcp021_odBoxOk 3
      ⟨24463, 25487, 1024, 25, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp021_od3_s1_108 :
    pcp021_odBoxOk 3
      ⟨25487, 26511, 1024, 24, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp021_od3_s1_109 :
    pcp021_odBoxOk 3
      ⟨26511, 27535, 1024, 23, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp021_od3_s1_110 :
    pcp021_odBoxOk 3
      ⟨27535, 28559, 1024, 22, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp021_od3_s1_111 :
    pcp021_odBoxOk 3
      ⟨28559, 29583, 1024, 21, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp021_od3_s1_112 :
    pcp021_odBoxOk 3
      ⟨29583, 30607, 1024, 20, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp021_od3_s1_113 :
    pcp021_odBoxOk 3
      ⟨30607, 31631, 1024, 19, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp021_od3_s1_114 :
    pcp021_odBoxOk 3
      ⟨31631, 32655, 1024, 18, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp021_od3_s1_115 :
    pcp021_odBoxOk 3
      ⟨32655, 33679, 1024, 17, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp021_od3_s1_116 :
    pcp021_odBoxOk 3
      ⟨33679, 34703, 1024, 16, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp021_od3_s1_117 :
    pcp021_odBoxOk 3
      ⟨34703, 35727, 1024, 15, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp021_od3_s1_118 :
    pcp021_odBoxOk 3
      ⟨35727, 37775, 1024, 14, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od3_s1_119 :
    pcp021_odBoxOk 3
      ⟨37775, 39823, 1024, 12, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp021_od3_s1_120 :
    pcp021_odBoxOk 3
      ⟨39823, 41871, 1024, 10, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp021_od3_s1_121 :
    pcp021_odBoxOk 3
      ⟨41871, 43919, 1024, 8, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp021_od3_s1_122 :
    pcp021_odBoxOk 3
      ⟨43919, 45967, 1024, 6, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp021_od3_s1_123 :
    pcp021_odBoxOk 3
      ⟨91934, 95119, 2048, 4, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp021_od3_s1_124 :
    pcp021_odBoxOk 3
      ⟨95119, 98304, 2048, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp021_od3_s1_boxes_c0 : List OddFastBox :=
  [⟨5273, 5275, 1024, 49, 16, 1, false⟩, ⟨5275, 5279, 1024, 49, 16, 1, false⟩,
   ⟨5279, 5287, 1024, 43, 18, 2, false⟩, ⟨5287, 5295, 1024, 43, 16, 1, false⟩,
   ⟨5295, 5303, 1024, 43, 15, 1, false⟩, ⟨5303, 5311, 1024, 43, 15, 1, false⟩,
   ⟨5311, 5319, 1024, 43, 14, 1, false⟩, ⟨5319, 5327, 1024, 43, 14, 1, false⟩,
   ⟨5327, 5335, 1024, 43, 14, 1, false⟩, ⟨5335, 5343, 1024, 43, 14, 1, false⟩,
   ⟨5343, 5359, 1024, 43, 16, 1, false⟩, ⟨5359, 5375, 1024, 43, 14, 1, false⟩,
   ⟨5375, 5391, 1024, 43, 14, 1, false⟩, ⟨5391, 5407, 1024, 43, 13, 1, false⟩,
   ⟨5407, 5423, 1024, 43, 13, 1, false⟩, ⟨5423, 5439, 1024, 43, 13, 1, false⟩,
   ⟨5439, 5455, 1024, 43, 13, 1, false⟩, ⟨5455, 5471, 1024, 43, 12, 1, false⟩,
   ⟨5471, 5487, 1024, 43, 12, 1, false⟩, ⟨5487, 5503, 1024, 43, 12, 1, false⟩,
   ⟨5503, 5519, 1024, 43, 12, 1, false⟩, ⟨5519, 5551, 1024, 43, 14, 1, false⟩,
   ⟨5551, 5583, 1024, 43, 13, 1, false⟩, ⟨5583, 5615, 1024, 43, 12, 1, false⟩,
   ⟨5615, 5647, 1024, 43, 12, 1, false⟩, ⟨5647, 5679, 1024, 43, 12, 1, false⟩,
   ⟨5679, 5711, 1024, 43, 11, 1, false⟩, ⟨5711, 5743, 1024, 43, 11, 1, false⟩,
   ⟨5743, 5775, 1024, 43, 11, 1, false⟩, ⟨5775, 5807, 1024, 43, 11, 1, false⟩,
   ⟨5807, 5839, 1024, 43, 10, 1, false⟩, ⟨5839, 5871, 1024, 43, 10, 1, false⟩,
   ⟨5871, 5903, 1024, 43, 10, 1, false⟩, ⟨5903, 5967, 1024, 43, 12, 1, false⟩,
   ⟨5967, 6031, 1024, 43, 11, 1, false⟩, ⟨6031, 6095, 1024, 43, 11, 1, false⟩,
   ⟨6095, 6159, 1024, 43, 10, 1, false⟩, ⟨6159, 6223, 1024, 42, 10, 1, false⟩,
   ⟨6223, 6287, 1024, 42, 9, 1, false⟩, ⟨6287, 6351, 1024, 42, 9, 1, false⟩,
   ⟨6351, 6415, 1024, 42, 9, 1, false⟩, ⟨6415, 6479, 1024, 42, 9, 1, false⟩,
   ⟨6479, 6543, 1024, 42, 9, 1, false⟩, ⟨6543, 6607, 1024, 42, 8, 1, false⟩,
   ⟨6607, 6671, 1024, 42, 8, 1, false⟩, ⟨6671, 6799, 1024, 42, 11, 1, false⟩,
   ⟨6799, 6927, 1024, 42, 10, 1, false⟩, ⟨6927, 7055, 1024, 42, 9, 1, false⟩,
   ⟨7055, 7183, 1024, 42, 9, 1, false⟩, ⟨7183, 7311, 1024, 41, 8, 1, false⟩,
   ⟨7311, 7439, 1024, 41, 8, 1, false⟩, ⟨7439, 7567, 1024, 41, 8, 1, false⟩,
   ⟨7567, 7695, 1024, 41, 7, 1, false⟩, ⟨7695, 7823, 1024, 41, 7, 1, false⟩,
   ⟨7823, 7951, 1024, 41, 7, 1, false⟩, ⟨7951, 8079, 1024, 41, 7, 1, false⟩,
   ⟨8079, 8207, 1024, 41, 7, 1, false⟩, ⟨8207, 8335, 1024, 40, 7, 1, false⟩,
   ⟨8335, 8463, 1024, 40, 7, 1, false⟩, ⟨8463, 8591, 1024, 40, 7, 1, false⟩]
def pcp021_od3_s1_boxes_c1 : List OddFastBox :=
  [⟨8591, 8719, 1024, 40, 6, 1, false⟩, ⟨8719, 8847, 1024, 40, 6, 1, false⟩,
   ⟨8847, 8975, 1024, 40, 6, 1, false⟩, ⟨8975, 9103, 1024, 40, 6, 1, false⟩,
   ⟨9103, 9359, 1024, 40, 10, 1, false⟩, ⟨9359, 9615, 1024, 39, 9, 1, false⟩,
   ⟨9615, 9871, 1024, 39, 8, 1, false⟩, ⟨9871, 10127, 1024, 39, 7, 1, false⟩,
   ⟨10127, 10383, 1024, 39, 7, 1, false⟩, ⟨10383, 10639, 1024, 38, 7, 1, false⟩,
   ⟨10639, 10895, 1024, 38, 7, 1, false⟩, ⟨10895, 11151, 1024, 38, 7, 1, false⟩,
   ⟨11151, 11407, 1024, 38, 7, 1, false⟩, ⟨11407, 11663, 1024, 37, 7, 1, false⟩,
   ⟨11663, 11919, 1024, 37, 6, 1, false⟩, ⟨11919, 12175, 1024, 37, 6, 1, false⟩,
   ⟨12175, 12431, 1024, 37, 6, 1, false⟩, ⟨12431, 12687, 1024, 36, 6, 1, false⟩,
   ⟨12687, 12943, 1024, 36, 6, 1, false⟩, ⟨12943, 13199, 1024, 36, 6, 1, false⟩,
   ⟨13199, 13455, 1024, 36, 6, 1, false⟩, ⟨13455, 13711, 1024, 35, 5, 1, false⟩,
   ⟨13711, 13967, 1024, 35, 5, 1, false⟩, ⟨13967, 14223, 1024, 35, 5, 1, false⟩,
   ⟨14223, 14479, 1024, 35, 5, 1, false⟩, ⟨14479, 14735, 1024, 34, 5, 1, false⟩,
   ⟨14735, 14991, 1024, 34, 5, 1, false⟩, ⟨14991, 15247, 1024, 34, 5, 1, false⟩,
   ⟨15247, 15503, 1024, 34, 5, 1, false⟩, ⟨15503, 15759, 1024, 33, 5, 1, false⟩,
   ⟨15759, 16015, 1024, 33, 5, 1, false⟩, ⟨16015, 16271, 1024, 33, 5, 1, false⟩,
   ⟨16271, 16783, 1024, 33, 7, 1, false⟩, ⟨16783, 17295, 1024, 32, 6, 1, false⟩,
   ⟨17295, 17807, 1024, 32, 6, 1, false⟩, ⟨17807, 18319, 1024, 31, 5, 1, false⟩,
   ⟨18319, 18831, 1024, 31, 5, 1, false⟩, ⟨18831, 19343, 1024, 30, 9, 0, false⟩,
   ⟨19343, 19855, 1024, 30, 6, 0, false⟩, ⟨19855, 20367, 1024, 29, 5, 0, false⟩,
   ⟨20367, 20879, 1024, 29, 5, 0, false⟩, ⟨20879, 21391, 1024, 28, 5, 0, false⟩,
   ⟨21391, 21903, 1024, 28, 5, 0, false⟩, ⟨21903, 22415, 1024, 27, 4, 0, false⟩,
   ⟨22415, 22927, 1024, 27, 4, 0, false⟩, ⟨22927, 23439, 1024, 26, 4, 0, false⟩,
   ⟨23439, 24463, 1024, 26, 6, 1, false⟩, ⟨24463, 25487, 1024, 25, 6, 0, false⟩,
   ⟨25487, 26511, 1024, 24, 5, 0, false⟩, ⟨26511, 27535, 1024, 23, 5, 0, false⟩,
   ⟨27535, 28559, 1024, 22, 5, 0, false⟩, ⟨28559, 29583, 1024, 21, 5, 0, false⟩,
   ⟨29583, 30607, 1024, 20, 4, 0, false⟩, ⟨30607, 31631, 1024, 19, 4, 0, false⟩,
   ⟨31631, 32655, 1024, 18, 4, 0, false⟩, ⟨32655, 33679, 1024, 17, 4, 0, false⟩,
   ⟨33679, 34703, 1024, 16, 4, 0, false⟩, ⟨34703, 35727, 1024, 15, 4, 0, false⟩,
   ⟨35727, 37775, 1024, 14, 7, 1, false⟩, ⟨37775, 39823, 1024, 12, 6, 0, false⟩]
def pcp021_od3_s1_boxes_c2 : List OddFastBox :=
  [⟨39823, 41871, 1024, 10, 5, 0, false⟩, ⟨41871, 43919, 1024, 8, 5, 0, false⟩,
   ⟨43919, 45967, 1024, 6, 5, 0, false⟩, ⟨91934, 95119, 2048, 4, 3, 0, false⟩,
   ⟨95119, 98304, 2048, 2, 2, 0, false⟩]
def pcp021_od3_s1_boxes : List OddFastBox :=
  pcp021_od3_s1_boxes_c0 ++ pcp021_od3_s1_boxes_c1 ++ pcp021_od3_s1_boxes_c2
private theorem pcp021_od3_s1_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp021_pPos pcp021_pNeg pcp021_pPosCol pcp021_pNegCol
      1030 1034 2754 2759 2000 3 48 1 98304 2048
      8591 1024 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp021_pPos pcp021_pNeg pcp021_pPosCol pcp021_pNegCol
      1030 1034 2754 2759 2000 3 48 1 98304 2048
      5273 1024 (pcp021_od3_s1_boxes_c0 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp021_od3_s1_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od3_s1_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od3_s1_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od3_s1_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od3_s1_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od3_s1_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od3_s1_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od3_s1_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od3_s1_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od3_s1_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od3_s1_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od3_s1_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od3_s1_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od3_s1_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od3_s1_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od3_s1_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od3_s1_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od3_s1_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od3_s1_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od3_s1_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od3_s1_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od3_s1_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od3_s1_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od3_s1_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od3_s1_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od3_s1_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od3_s1_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od3_s1_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od3_s1_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od3_s1_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od3_s1_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od3_s1_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od3_s1_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od3_s1_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od3_s1_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od3_s1_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od3_s1_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od3_s1_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od3_s1_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od3_s1_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od3_s1_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od3_s1_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od3_s1_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od3_s1_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od3_s1_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od3_s1_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od3_s1_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od3_s1_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od3_s1_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od3_s1_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od3_s1_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od3_s1_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od3_s1_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od3_s1_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od3_s1_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od3_s1_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od3_s1_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od3_s1_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od3_s1_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od3_s1_59 <|
  hr
private theorem pcp021_od3_s1_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp021_pPos pcp021_pNeg pcp021_pPosCol pcp021_pNegCol
      1030 1034 2754 2759 2000 3 48 1 98304 2048
      39823 1024 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp021_pPos pcp021_pNeg pcp021_pPosCol pcp021_pNegCol
      1030 1034 2754 2759 2000 3 48 1 98304 2048
      8591 1024 (pcp021_od3_s1_boxes_c1 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp021_od3_s1_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od3_s1_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od3_s1_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od3_s1_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od3_s1_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od3_s1_65 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od3_s1_66 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od3_s1_67 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od3_s1_68 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od3_s1_69 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od3_s1_70 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od3_s1_71 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od3_s1_72 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od3_s1_73 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od3_s1_74 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od3_s1_75 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od3_s1_76 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od3_s1_77 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od3_s1_78 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od3_s1_79 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od3_s1_80 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od3_s1_81 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od3_s1_82 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od3_s1_83 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od3_s1_84 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od3_s1_85 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od3_s1_86 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od3_s1_87 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od3_s1_88 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od3_s1_89 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od3_s1_90 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od3_s1_91 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od3_s1_92 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od3_s1_93 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od3_s1_94 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od3_s1_95 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od3_s1_96 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od3_s1_97 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od3_s1_98 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od3_s1_99 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od3_s1_100 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od3_s1_101 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od3_s1_102 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od3_s1_103 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od3_s1_104 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od3_s1_105 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od3_s1_106 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od3_s1_107 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od3_s1_108 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od3_s1_109 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od3_s1_110 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od3_s1_111 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od3_s1_112 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od3_s1_113 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od3_s1_114 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od3_s1_115 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od3_s1_116 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od3_s1_117 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od3_s1_118 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od3_s1_119 <|
  hr
private theorem pcp021_od3_s1_ok_last :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp021_pPos pcp021_pNeg pcp021_pPosCol pcp021_pNegCol
      1030 1034 2754 2759 2000 3 48 1 98304 2048
      39823 1024 pcp021_od3_s1_boxes_c2 = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp021_od3_s1_120 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od3_s1_121 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od3_s1_122 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od3_s1_123 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od3_s1_124 <|
  checkOddSegFast_nil (by decide)
theorem pcp021_od3_s1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp021_pPos pcp021_pNeg pcp021_pPosCol pcp021_pNegCol
      1030 1034 2754 2759 2000 3 48 1 98304 2048
      5273 1024 pcp021_od3_s1_boxes = true :=
  pcp021_od3_s1_ok_s0 <|
  pcp021_od3_s1_ok_s1 <|
  pcp021_od3_s1_ok_last

theorem pcp021_od3_s1 :
    OnRect 1030 1034 2754 2759 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp021_alpha 48 1 3
        5273 1024 98304 2048) :=
  pcp021_oddSeg 3 5273 1024 (by decide) 98304 2048 (by decide)
    pcp021_od3_s1_boxes rfl pcp021_od3_s1_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
