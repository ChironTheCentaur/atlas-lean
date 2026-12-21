/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP014Core

/-!
# Parent Odd Continuum Chunk 7 for `[103/200,517/1000]x[129/100,13/10]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp014_od7_s0_0 :
    pcp014_odBoxOk 7
      ⟨128, 129, 16, 40, 8, 1, true⟩ = true := by
  decide +kernel
theorem pcp014_od7_s0_1 :
    pcp014_odBoxOk 7
      ⟨129, 130, 16, 40, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp014_od7_s0_2 :
    pcp014_odBoxOk 7
      ⟨130, 131, 16, 40, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp014_od7_s0_3 :
    pcp014_odBoxOk 7
      ⟨131, 132, 16, 40, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp014_od7_s0_4 :
    pcp014_odBoxOk 7
      ⟨264, 265, 32, 40, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp014_od7_s0_5 :
    pcp014_odBoxOk 7
      ⟨265, 266, 32, 40, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp014_od7_s0_6 :
    pcp014_odBoxOk 7
      ⟨266, 267, 32, 40, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp014_od7_s0_7 :
    pcp014_odBoxOk 7
      ⟨267, 268, 32, 40, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp014_od7_s0_8 :
    pcp014_odBoxOk 7
      ⟨536, 537, 64, 40, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp014_od7_s0_9 :
    pcp014_odBoxOk 7
      ⟨1074, 1075, 128, 40, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp014_od7_s0_10 :
    pcp014_odBoxOk 7
      ⟨1075, 1076, 128, 40, 15, 4, true⟩ = true := by
  decide +kernel
theorem pcp014_od7_s0_11 :
    pcp014_odBoxOk 7
      ⟨8608, 8609, 1024, 46, 16, 5, true⟩ = true := by
  decide +kernel
def pcp014_od7_s0_boxes : List OddFastBox :=
  [⟨128, 129, 16, 40, 8, 1, true⟩, ⟨129, 130, 16, 40, 9, 1, true⟩,
   ⟨130, 131, 16, 40, 10, 1, true⟩, ⟨131, 132, 16, 40, 11, 1, true⟩,
   ⟨264, 265, 32, 40, 10, 1, true⟩, ⟨265, 266, 32, 40, 10, 1, true⟩,
   ⟨266, 267, 32, 40, 11, 1, true⟩, ⟨267, 268, 32, 40, 13, 1, true⟩,
   ⟨536, 537, 64, 40, 12, 1, true⟩, ⟨1074, 1075, 128, 40, 12, 1, true⟩,
   ⟨1075, 1076, 128, 40, 15, 4, true⟩, ⟨8608, 8609, 1024, 46, 16, 5, true⟩]
theorem pcp014_od7_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp014_pPos pcp014_pNeg pcp014_pPosCol pcp014_pNegCol
      515 517 1290 1300 1000 7 48 1 8609 1024 128 16 pcp014_od7_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp014_od7_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od7_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od7_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od7_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od7_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od7_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od7_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od7_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od7_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od7_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od7_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od7_s0_11 <|
  checkOddSegFast_nil (by decide)

theorem pcp014_od7_s0 :
    OnRect 515 517 1290 1300 1000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp014_alpha 48 1 7
        128 16 8609 1024) :=
  pcp014_oddSeg 7 128 16 (by decide) 8609 1024 (by decide)
    pcp014_od7_s0_boxes rfl pcp014_od7_s0_ok

theorem pcp014_od7_s1_0 :
    pcp014_odBoxOk 7
      ⟨8881, 8883, 1024, 46, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od7_s1_1 :
    pcp014_odBoxOk 7
      ⟨8883, 8887, 1024, 46, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od7_s1_2 :
    pcp014_odBoxOk 7
      ⟨8887, 8895, 1024, 40, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od7_s1_3 :
    pcp014_odBoxOk 7
      ⟨8895, 8911, 1024, 40, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od7_s1_4 :
    pcp014_odBoxOk 7
      ⟨8911, 8943, 1024, 40, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od7_s1_5 :
    pcp014_odBoxOk 7
      ⟨8943, 8975, 1024, 40, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od7_s1_6 :
    pcp014_odBoxOk 7
      ⟨8975, 9007, 1024, 40, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od7_s1_7 :
    pcp014_odBoxOk 7
      ⟨9007, 9039, 1024, 40, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od7_s1_8 :
    pcp014_odBoxOk 7
      ⟨9039, 9071, 1024, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od7_s1_9 :
    pcp014_odBoxOk 7
      ⟨9071, 9103, 1024, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od7_s1_10 :
    pcp014_odBoxOk 7
      ⟨9103, 9167, 1024, 40, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od7_s1_11 :
    pcp014_odBoxOk 7
      ⟨9167, 9231, 1024, 40, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od7_s1_12 :
    pcp014_odBoxOk 7
      ⟨9231, 9295, 1024, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od7_s1_13 :
    pcp014_odBoxOk 7
      ⟨9295, 9359, 1024, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od7_s1_14 :
    pcp014_odBoxOk 7
      ⟨9359, 9423, 1024, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od7_s1_15 :
    pcp014_odBoxOk 7
      ⟨9423, 9487, 1024, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od7_s1_16 :
    pcp014_odBoxOk 7
      ⟨9487, 9551, 1024, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od7_s1_17 :
    pcp014_odBoxOk 7
      ⟨9551, 9615, 1024, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od7_s1_18 :
    pcp014_odBoxOk 7
      ⟨9615, 9679, 1024, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od7_s1_19 :
    pcp014_odBoxOk 7
      ⟨9679, 9743, 1024, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od7_s1_20 :
    pcp014_odBoxOk 7
      ⟨9743, 9871, 1024, 39, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od7_s1_21 :
    pcp014_odBoxOk 7
      ⟨9871, 9999, 1024, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od7_s1_22 :
    pcp014_odBoxOk 7
      ⟨9999, 10127, 1024, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od7_s1_23 :
    pcp014_odBoxOk 7
      ⟨10127, 10255, 1024, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od7_s1_24 :
    pcp014_odBoxOk 7
      ⟨10255, 10383, 1024, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od7_s1_25 :
    pcp014_odBoxOk 7
      ⟨10383, 10511, 1024, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od7_s1_26 :
    pcp014_odBoxOk 7
      ⟨10511, 10639, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od7_s1_27 :
    pcp014_odBoxOk 7
      ⟨10639, 10767, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od7_s1_28 :
    pcp014_odBoxOk 7
      ⟨10767, 10895, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od7_s1_29 :
    pcp014_odBoxOk 7
      ⟨10895, 11023, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od7_s1_30 :
    pcp014_odBoxOk 7
      ⟨11023, 11151, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od7_s1_31 :
    pcp014_odBoxOk 7
      ⟨11151, 11279, 1024, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od7_s1_32 :
    pcp014_odBoxOk 7
      ⟨11279, 11407, 1024, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od7_s1_33 :
    pcp014_odBoxOk 7
      ⟨11407, 11535, 1024, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od7_s1_34 :
    pcp014_odBoxOk 7
      ⟨11535, 11791, 1024, 37, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od7_s1_35 :
    pcp014_odBoxOk 7
      ⟨11791, 12047, 1024, 37, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od7_s1_36 :
    pcp014_odBoxOk 7
      ⟨12047, 12303, 1024, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od7_s1_37 :
    pcp014_odBoxOk 7
      ⟨12303, 12559, 1024, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od7_s1_38 :
    pcp014_odBoxOk 7
      ⟨12559, 12815, 1024, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od7_s1_39 :
    pcp014_odBoxOk 7
      ⟨12815, 13071, 1024, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od7_s1_40 :
    pcp014_odBoxOk 7
      ⟨13071, 13327, 1024, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od7_s1_41 :
    pcp014_odBoxOk 7
      ⟨13327, 13583, 1024, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od7_s1_42 :
    pcp014_odBoxOk 7
      ⟨13583, 13839, 1024, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od7_s1_43 :
    pcp014_odBoxOk 7
      ⟨13839, 14095, 1024, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od7_s1_44 :
    pcp014_odBoxOk 7
      ⟨14095, 14351, 1024, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od7_s1_45 :
    pcp014_odBoxOk 7
      ⟨14351, 14607, 1024, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od7_s1_46 :
    pcp014_odBoxOk 7
      ⟨14607, 14863, 1024, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od7_s1_47 :
    pcp014_odBoxOk 7
      ⟨14863, 15375, 1024, 34, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od7_s1_48 :
    pcp014_odBoxOk 7
      ⟨15375, 15887, 1024, 33, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od7_s1_49 :
    pcp014_odBoxOk 7
      ⟨15887, 16399, 1024, 33, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od7_s1_50 :
    pcp014_odBoxOk 7
      ⟨16399, 16911, 1024, 32, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od7_s1_51 :
    pcp014_odBoxOk 7
      ⟨16911, 17423, 1024, 32, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od7_s1_52 :
    pcp014_odBoxOk 7
      ⟨17423, 17935, 1024, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od7_s1_53 :
    pcp014_odBoxOk 7
      ⟨17935, 18447, 1024, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od7_s1_54 :
    pcp014_odBoxOk 7
      ⟨18447, 18959, 1024, 30, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od7_s1_55 :
    pcp014_odBoxOk 7
      ⟨18959, 19471, 1024, 30, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od7_s1_56 :
    pcp014_odBoxOk 7
      ⟨19471, 19983, 1024, 29, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od7_s1_57 :
    pcp014_odBoxOk 7
      ⟨19983, 21007, 1024, 29, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od7_s1_58 :
    pcp014_odBoxOk 7
      ⟨21007, 22031, 1024, 28, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od7_s1_59 :
    pcp014_odBoxOk 7
      ⟨22031, 23055, 1024, 27, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od7_s1_60 :
    pcp014_odBoxOk 7
      ⟨23055, 24079, 1024, 26, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp014_od7_s1_61 :
    pcp014_odBoxOk 7
      ⟨24079, 25103, 1024, 25, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp014_od7_s1_62 :
    pcp014_odBoxOk 7
      ⟨25103, 26127, 1024, 24, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp014_od7_s1_63 :
    pcp014_odBoxOk 7
      ⟨26127, 27151, 1024, 23, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp014_od7_s1_64 :
    pcp014_odBoxOk 7
      ⟨27151, 28175, 1024, 22, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp014_od7_s1_65 :
    pcp014_odBoxOk 7
      ⟨28175, 29199, 1024, 21, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp014_od7_s1_66 :
    pcp014_odBoxOk 7
      ⟨29199, 30223, 1024, 20, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp014_od7_s1_67 :
    pcp014_odBoxOk 7
      ⟨30223, 32271, 1024, 19, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od7_s1_68 :
    pcp014_odBoxOk 7
      ⟨32271, 34319, 1024, 17, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp014_od7_s1_69 :
    pcp014_odBoxOk 7
      ⟨34319, 36367, 1024, 15, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp014_od7_s1_70 :
    pcp014_odBoxOk 7
      ⟨36367, 38415, 1024, 13, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp014_od7_s1_71 :
    pcp014_odBoxOk 7
      ⟨38415, 40463, 1024, 11, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp014_od7_s1_72 :
    pcp014_odBoxOk 7
      ⟨40463, 42511, 1024, 9, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp014_od7_s1_73 :
    pcp014_odBoxOk 7
      ⟨42511, 44559, 1024, 7, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp014_od7_s1_74 :
    pcp014_odBoxOk 7
      ⟨44559, 46607, 1024, 5, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp014_od7_s1_75 :
    pcp014_odBoxOk 7
      ⟨46607, 49152, 1024, 3, 3, 0, false⟩ = true := by
  decide +kernel
def pcp014_od7_s1_boxes : List OddFastBox :=
  [⟨8881, 8883, 1024, 46, 12, 1, false⟩, ⟨8883, 8887, 1024, 46, 11, 1, false⟩,
   ⟨8887, 8895, 1024, 40, 11, 1, false⟩, ⟨8895, 8911, 1024, 40, 11, 1, false⟩,
   ⟨8911, 8943, 1024, 40, 14, 1, false⟩, ⟨8943, 8975, 1024, 40, 11, 1, false⟩,
   ⟨8975, 9007, 1024, 40, 10, 1, false⟩, ⟨9007, 9039, 1024, 40, 10, 1, false⟩,
   ⟨9039, 9071, 1024, 40, 9, 1, false⟩, ⟨9071, 9103, 1024, 40, 9, 1, false⟩,
   ⟨9103, 9167, 1024, 40, 11, 1, false⟩, ⟨9167, 9231, 1024, 40, 10, 1, false⟩,
   ⟨9231, 9295, 1024, 39, 9, 1, false⟩, ⟨9295, 9359, 1024, 39, 9, 1, false⟩,
   ⟨9359, 9423, 1024, 39, 8, 1, false⟩, ⟨9423, 9487, 1024, 39, 8, 1, false⟩,
   ⟨9487, 9551, 1024, 39, 8, 1, false⟩, ⟨9551, 9615, 1024, 39, 8, 1, false⟩,
   ⟨9615, 9679, 1024, 39, 8, 1, false⟩, ⟨9679, 9743, 1024, 39, 8, 1, false⟩,
   ⟨9743, 9871, 1024, 39, 10, 1, false⟩, ⟨9871, 9999, 1024, 39, 9, 1, false⟩,
   ⟨9999, 10127, 1024, 39, 8, 1, false⟩, ⟨10127, 10255, 1024, 39, 8, 1, false⟩,
   ⟨10255, 10383, 1024, 38, 8, 1, false⟩, ⟨10383, 10511, 1024, 38, 8, 1, false⟩,
   ⟨10511, 10639, 1024, 38, 7, 1, false⟩, ⟨10639, 10767, 1024, 38, 7, 1, false⟩,
   ⟨10767, 10895, 1024, 38, 7, 1, false⟩, ⟨10895, 11023, 1024, 38, 7, 1, false⟩,
   ⟨11023, 11151, 1024, 38, 7, 1, false⟩, ⟨11151, 11279, 1024, 38, 6, 1, false⟩,
   ⟨11279, 11407, 1024, 37, 6, 1, false⟩, ⟨11407, 11535, 1024, 37, 6, 1, false⟩,
   ⟨11535, 11791, 1024, 37, 9, 1, false⟩, ⟨11791, 12047, 1024, 37, 8, 1, false⟩,
   ⟨12047, 12303, 1024, 37, 7, 1, false⟩, ⟨12303, 12559, 1024, 36, 7, 1, false⟩,
   ⟨12559, 12815, 1024, 36, 7, 1, false⟩, ⟨12815, 13071, 1024, 36, 6, 1, false⟩,
   ⟨13071, 13327, 1024, 36, 6, 1, false⟩, ⟨13327, 13583, 1024, 35, 6, 1, false⟩,
   ⟨13583, 13839, 1024, 35, 6, 1, false⟩, ⟨13839, 14095, 1024, 35, 6, 1, false⟩,
   ⟨14095, 14351, 1024, 35, 6, 1, false⟩, ⟨14351, 14607, 1024, 34, 6, 1, false⟩,
   ⟨14607, 14863, 1024, 34, 5, 1, false⟩, ⟨14863, 15375, 1024, 34, 8, 1, false⟩,
   ⟨15375, 15887, 1024, 33, 6, 1, false⟩, ⟨15887, 16399, 1024, 33, 6, 1, false⟩,
   ⟨16399, 16911, 1024, 32, 6, 1, false⟩, ⟨16911, 17423, 1024, 32, 6, 1, false⟩,
   ⟨17423, 17935, 1024, 31, 5, 1, false⟩, ⟨17935, 18447, 1024, 31, 5, 1, false⟩,
   ⟨18447, 18959, 1024, 30, 5, 1, false⟩, ⟨18959, 19471, 1024, 30, 5, 1, false⟩,
   ⟨19471, 19983, 1024, 29, 5, 1, false⟩, ⟨19983, 21007, 1024, 29, 8, 1, false⟩,
   ⟨21007, 22031, 1024, 28, 6, 1, false⟩, ⟨22031, 23055, 1024, 27, 6, 1, false⟩,
   ⟨23055, 24079, 1024, 26, 6, 0, false⟩, ⟨24079, 25103, 1024, 25, 6, 0, false⟩,
   ⟨25103, 26127, 1024, 24, 5, 0, false⟩, ⟨26127, 27151, 1024, 23, 5, 0, false⟩,
   ⟨27151, 28175, 1024, 22, 5, 0, false⟩, ⟨28175, 29199, 1024, 21, 4, 0, false⟩,
   ⟨29199, 30223, 1024, 20, 4, 0, false⟩, ⟨30223, 32271, 1024, 19, 6, 1, false⟩,
   ⟨32271, 34319, 1024, 17, 6, 0, false⟩, ⟨34319, 36367, 1024, 15, 6, 0, false⟩,
   ⟨36367, 38415, 1024, 13, 5, 0, false⟩, ⟨38415, 40463, 1024, 11, 5, 0, false⟩,
   ⟨40463, 42511, 1024, 9, 5, 0, false⟩, ⟨42511, 44559, 1024, 7, 4, 0, false⟩,
   ⟨44559, 46607, 1024, 5, 4, 0, false⟩, ⟨46607, 49152, 1024, 3, 3, 0, false⟩]
theorem pcp014_od7_s1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp014_pPos pcp014_pNeg pcp014_pPosCol pcp014_pNegCol
      515 517 1290 1300 1000 7 48 1 49152 1024 8881 1024 pcp014_od7_s1_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp014_od7_s1_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od7_s1_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od7_s1_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od7_s1_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od7_s1_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od7_s1_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od7_s1_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od7_s1_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od7_s1_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od7_s1_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od7_s1_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od7_s1_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od7_s1_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od7_s1_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od7_s1_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od7_s1_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od7_s1_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od7_s1_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od7_s1_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od7_s1_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od7_s1_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od7_s1_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od7_s1_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od7_s1_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od7_s1_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od7_s1_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od7_s1_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od7_s1_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od7_s1_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od7_s1_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od7_s1_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od7_s1_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od7_s1_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od7_s1_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od7_s1_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od7_s1_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od7_s1_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od7_s1_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od7_s1_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od7_s1_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od7_s1_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od7_s1_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od7_s1_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od7_s1_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od7_s1_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od7_s1_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od7_s1_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od7_s1_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od7_s1_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od7_s1_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od7_s1_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od7_s1_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od7_s1_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od7_s1_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od7_s1_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od7_s1_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od7_s1_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od7_s1_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od7_s1_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od7_s1_59 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od7_s1_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od7_s1_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od7_s1_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od7_s1_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od7_s1_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od7_s1_65 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od7_s1_66 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od7_s1_67 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od7_s1_68 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od7_s1_69 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od7_s1_70 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od7_s1_71 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od7_s1_72 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od7_s1_73 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od7_s1_74 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od7_s1_75 <|
  checkOddSegFast_nil (by decide)

theorem pcp014_od7_s1 :
    OnRect 515 517 1290 1300 1000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp014_alpha 48 1 7
        8881 1024 49152 1024) :=
  pcp014_oddSeg 7 8881 1024 (by decide) 49152 1024 (by decide)
    pcp014_od7_s1_boxes rfl pcp014_od7_s1_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
