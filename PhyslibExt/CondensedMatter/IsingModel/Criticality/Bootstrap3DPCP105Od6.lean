/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP105Core

/-!
# Parent Odd Continuum Chunk 6 for `[103/200,517/1000]x[123/100,31/25]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp105_od6_s0_0 :
    pcp105_odBoxOk 6
      ⟨112, 113, 16, 41, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp105_od6_s0_1 :
    pcp105_odBoxOk 6
      ⟨113, 114, 16, 41, 15, 1, true⟩ = true := by
  decide +kernel
theorem pcp105_od6_s0_2 :
    pcp105_odBoxOk 6
      ⟨228, 229, 32, 41, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp105_od6_s0_3 :
    pcp105_odBoxOk 6
      ⟨229, 230, 32, 41, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp105_od6_s0_4 :
    pcp105_odBoxOk 6
      ⟨460, 461, 64, 41, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp105_od6_s0_5 :
    pcp105_odBoxOk 6
      ⟨461, 462, 64, 41, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp105_od6_s0_6 :
    pcp105_odBoxOk 6
      ⟨924, 925, 128, 41, 14, 1, true⟩ = true := by
  decide +kernel
theorem pcp105_od6_s0_7 :
    pcp105_odBoxOk 6
      ⟨925, 926, 128, 41, 14, 4, true⟩ = true := by
  decide +kernel
theorem pcp105_od6_s0_8 :
    pcp105_odBoxOk 6
      ⟨7408, 7409, 1024, 47, 15, 4, true⟩ = true := by
  decide +kernel
def pcp105_od6_s0_boxes : List OddFastBox :=
  [⟨112, 113, 16, 41, 11, 1, true⟩, ⟨113, 114, 16, 41, 15, 1, true⟩,
   ⟨228, 229, 32, 41, 11, 1, true⟩, ⟨229, 230, 32, 41, 12, 1, true⟩,
   ⟨460, 461, 64, 41, 12, 1, true⟩, ⟨461, 462, 64, 41, 13, 1, true⟩,
   ⟨924, 925, 128, 41, 14, 1, true⟩, ⟨925, 926, 128, 41, 14, 4, true⟩,
   ⟨7408, 7409, 1024, 47, 15, 4, true⟩]
theorem pcp105_od6_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp105_pPos pcp105_pNeg pcp105_pPosCol pcp105_pNegCol
      515 517 1230 1240 1000 6 48 1 7409 1024 112 16 pcp105_od6_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp105_od6_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od6_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od6_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od6_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od6_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od6_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od6_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od6_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od6_s0_8 <|
  checkOddSegFast_nil (by decide)

theorem pcp105_od6_s0 :
    OnRect 515 517 1230 1240 1000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp105_alpha 48 1 6
        112 16 7409 1024) :=
  pcp105_oddSeg 6 112 16 (by decide) 7409 1024 (by decide)
    pcp105_od6_s0_boxes rfl pcp105_od6_s0_ok

theorem pcp105_od6_s1_0 :
    pcp105_odBoxOk 6
      ⟨7665, 7667, 1024, 47, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp105_od6_s1_1 :
    pcp105_odBoxOk 6
      ⟨7667, 7671, 1024, 47, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp105_od6_s1_2 :
    pcp105_odBoxOk 6
      ⟨7671, 7679, 1024, 41, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp105_od6_s1_3 :
    pcp105_odBoxOk 6
      ⟨7679, 7695, 1024, 41, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp105_od6_s1_4 :
    pcp105_odBoxOk 6
      ⟨7695, 7711, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od6_s1_5 :
    pcp105_odBoxOk 6
      ⟨7711, 7743, 1024, 41, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od6_s1_6 :
    pcp105_odBoxOk 6
      ⟨7743, 7775, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od6_s1_7 :
    pcp105_odBoxOk 6
      ⟨7775, 7807, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od6_s1_8 :
    pcp105_odBoxOk 6
      ⟨7807, 7839, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od6_s1_9 :
    pcp105_odBoxOk 6
      ⟨7839, 7903, 1024, 41, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od6_s1_10 :
    pcp105_odBoxOk 6
      ⟨7903, 7967, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od6_s1_11 :
    pcp105_odBoxOk 6
      ⟨7967, 8031, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od6_s1_12 :
    pcp105_odBoxOk 6
      ⟨8031, 8095, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od6_s1_13 :
    pcp105_odBoxOk 6
      ⟨8095, 8159, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od6_s1_14 :
    pcp105_odBoxOk 6
      ⟨8159, 8223, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od6_s1_15 :
    pcp105_odBoxOk 6
      ⟨8223, 8351, 1024, 40, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od6_s1_16 :
    pcp105_odBoxOk 6
      ⟨8351, 8479, 1024, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od6_s1_17 :
    pcp105_odBoxOk 6
      ⟨8479, 8607, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od6_s1_18 :
    pcp105_odBoxOk 6
      ⟨8607, 8735, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od6_s1_19 :
    pcp105_odBoxOk 6
      ⟨8735, 8863, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od6_s1_20 :
    pcp105_odBoxOk 6
      ⟨8863, 8991, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od6_s1_21 :
    pcp105_odBoxOk 6
      ⟨8991, 9119, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od6_s1_22 :
    pcp105_odBoxOk 6
      ⟨9119, 9375, 1024, 40, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od6_s1_23 :
    pcp105_odBoxOk 6
      ⟨9375, 9631, 1024, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od6_s1_24 :
    pcp105_odBoxOk 6
      ⟨9631, 9887, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od6_s1_25 :
    pcp105_odBoxOk 6
      ⟨9887, 10143, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od6_s1_26 :
    pcp105_odBoxOk 6
      ⟨10143, 10399, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od6_s1_27 :
    pcp105_odBoxOk 6
      ⟨10399, 10655, 1024, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od6_s1_28 :
    pcp105_odBoxOk 6
      ⟨10655, 10911, 1024, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od6_s1_29 :
    pcp105_odBoxOk 6
      ⟨10911, 11167, 1024, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od6_s1_30 :
    pcp105_odBoxOk 6
      ⟨11167, 11679, 1024, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od6_s1_31 :
    pcp105_odBoxOk 6
      ⟨11679, 12191, 1024, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od6_s1_32 :
    pcp105_odBoxOk 6
      ⟨12191, 12703, 1024, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od6_s1_33 :
    pcp105_odBoxOk 6
      ⟨12703, 13215, 1024, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od6_s1_34 :
    pcp105_odBoxOk 6
      ⟨13215, 13727, 1024, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od6_s1_35 :
    pcp105_odBoxOk 6
      ⟨13727, 14239, 1024, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od6_s1_36 :
    pcp105_odBoxOk 6
      ⟨14239, 14751, 1024, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od6_s1_37 :
    pcp105_odBoxOk 6
      ⟨14751, 15775, 1024, 34, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od6_s1_38 :
    pcp105_odBoxOk 6
      ⟨15775, 16799, 1024, 33, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od6_s1_39 :
    pcp105_odBoxOk 6
      ⟨16799, 17823, 1024, 32, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od6_s1_40 :
    pcp105_odBoxOk 6
      ⟨17823, 18847, 1024, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od6_s1_41 :
    pcp105_odBoxOk 6
      ⟨18847, 19871, 1024, 30, 8, 0, false⟩ = true := by
  decide +kernel
theorem pcp105_od6_s1_42 :
    pcp105_odBoxOk 6
      ⟨19871, 20895, 1024, 29, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp105_od6_s1_43 :
    pcp105_odBoxOk 6
      ⟨20895, 21919, 1024, 28, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp105_od6_s1_44 :
    pcp105_odBoxOk 6
      ⟨21919, 23967, 1024, 27, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od6_s1_45 :
    pcp105_odBoxOk 6
      ⟨23967, 26015, 1024, 25, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp105_od6_s1_46 :
    pcp105_odBoxOk 6
      ⟨26015, 28063, 1024, 23, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp105_od6_s1_47 :
    pcp105_odBoxOk 6
      ⟨28063, 30111, 1024, 21, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp105_od6_s1_48 :
    pcp105_odBoxOk 6
      ⟨30111, 32159, 1024, 19, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp105_od6_s1_49 :
    pcp105_odBoxOk 6
      ⟨32159, 34207, 1024, 17, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp105_od6_s1_50 :
    pcp105_odBoxOk 6
      ⟨34207, 36255, 1024, 15, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp105_od6_s1_51 :
    pcp105_odBoxOk 6
      ⟨36255, 40351, 1024, 13, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp105_od6_s1_52 :
    pcp105_odBoxOk 6
      ⟨40351, 44447, 1024, 9, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp105_od6_s1_53 :
    pcp105_odBoxOk 6
      ⟨44447, 48543, 1024, 5, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp105_od6_s1_54 :
    pcp105_odBoxOk 6
      ⟨48543, 49152, 1024, 1, 1, 0, false⟩ = true := by
  decide +kernel
def pcp105_od6_s1_boxes : List OddFastBox :=
  [⟨7665, 7667, 1024, 47, 13, 1, true⟩, ⟨7667, 7671, 1024, 47, 13, 1, true⟩,
   ⟨7671, 7679, 1024, 41, 13, 1, true⟩, ⟨7679, 7695, 1024, 41, 13, 1, true⟩,
   ⟨7695, 7711, 1024, 41, 11, 1, false⟩, ⟨7711, 7743, 1024, 41, 13, 1, false⟩,
   ⟨7743, 7775, 1024, 41, 11, 1, false⟩, ⟨7775, 7807, 1024, 41, 11, 1, false⟩,
   ⟨7807, 7839, 1024, 41, 10, 1, false⟩, ⟨7839, 7903, 1024, 41, 12, 1, false⟩,
   ⟨7903, 7967, 1024, 41, 10, 1, false⟩, ⟨7967, 8031, 1024, 41, 9, 1, false⟩,
   ⟨8031, 8095, 1024, 41, 9, 1, false⟩, ⟨8095, 8159, 1024, 41, 9, 1, false⟩,
   ⟨8159, 8223, 1024, 41, 8, 1, false⟩, ⟨8223, 8351, 1024, 40, 10, 1, false⟩,
   ⟨8351, 8479, 1024, 40, 9, 1, false⟩, ⟨8479, 8607, 1024, 40, 8, 1, false⟩,
   ⟨8607, 8735, 1024, 40, 8, 1, false⟩, ⟨8735, 8863, 1024, 40, 8, 1, false⟩,
   ⟨8863, 8991, 1024, 40, 7, 1, false⟩, ⟨8991, 9119, 1024, 40, 7, 1, false⟩,
   ⟨9119, 9375, 1024, 40, 10, 1, false⟩, ⟨9375, 9631, 1024, 39, 8, 1, false⟩,
   ⟨9631, 9887, 1024, 39, 7, 1, false⟩, ⟨9887, 10143, 1024, 39, 7, 1, false⟩,
   ⟨10143, 10399, 1024, 39, 7, 1, false⟩, ⟨10399, 10655, 1024, 38, 6, 1, false⟩,
   ⟨10655, 10911, 1024, 38, 6, 1, false⟩, ⟨10911, 11167, 1024, 38, 6, 1, false⟩,
   ⟨11167, 11679, 1024, 38, 8, 1, false⟩, ⟨11679, 12191, 1024, 37, 7, 1, false⟩,
   ⟨12191, 12703, 1024, 37, 6, 1, false⟩, ⟨12703, 13215, 1024, 36, 6, 1, false⟩,
   ⟨13215, 13727, 1024, 36, 6, 1, false⟩, ⟨13727, 14239, 1024, 35, 5, 1, false⟩,
   ⟨14239, 14751, 1024, 35, 5, 1, false⟩, ⟨14751, 15775, 1024, 34, 8, 1, false⟩,
   ⟨15775, 16799, 1024, 33, 6, 1, false⟩, ⟨16799, 17823, 1024, 32, 6, 1, false⟩,
   ⟨17823, 18847, 1024, 31, 5, 1, false⟩, ⟨18847, 19871, 1024, 30, 8, 0, false⟩,
   ⟨19871, 20895, 1024, 29, 6, 0, false⟩, ⟨20895, 21919, 1024, 28, 5, 0, false⟩,
   ⟨21919, 23967, 1024, 27, 7, 1, false⟩, ⟨23967, 26015, 1024, 25, 6, 0, false⟩,
   ⟨26015, 28063, 1024, 23, 6, 0, false⟩, ⟨28063, 30111, 1024, 21, 5, 0, false⟩,
   ⟨30111, 32159, 1024, 19, 5, 0, false⟩, ⟨32159, 34207, 1024, 17, 5, 0, false⟩,
   ⟨34207, 36255, 1024, 15, 4, 0, false⟩, ⟨36255, 40351, 1024, 13, 7, 0, false⟩,
   ⟨40351, 44447, 1024, 9, 6, 0, false⟩, ⟨44447, 48543, 1024, 5, 4, 0, false⟩,
   ⟨48543, 49152, 1024, 1, 1, 0, false⟩]
theorem pcp105_od6_s1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp105_pPos pcp105_pNeg pcp105_pPosCol pcp105_pNegCol
      515 517 1230 1240 1000 6 48 1 49152 1024 7665 1024 pcp105_od6_s1_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp105_od6_s1_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od6_s1_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od6_s1_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od6_s1_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od6_s1_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od6_s1_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od6_s1_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od6_s1_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od6_s1_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od6_s1_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od6_s1_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od6_s1_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od6_s1_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od6_s1_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od6_s1_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od6_s1_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od6_s1_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od6_s1_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od6_s1_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od6_s1_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od6_s1_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od6_s1_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od6_s1_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od6_s1_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od6_s1_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od6_s1_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od6_s1_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od6_s1_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od6_s1_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od6_s1_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od6_s1_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od6_s1_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od6_s1_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od6_s1_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od6_s1_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od6_s1_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od6_s1_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od6_s1_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od6_s1_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od6_s1_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od6_s1_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od6_s1_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od6_s1_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od6_s1_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od6_s1_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od6_s1_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od6_s1_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od6_s1_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od6_s1_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od6_s1_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od6_s1_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od6_s1_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od6_s1_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od6_s1_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od6_s1_54 <|
  checkOddSegFast_nil (by decide)

theorem pcp105_od6_s1 :
    OnRect 515 517 1230 1240 1000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp105_alpha 48 1 6
        7665 1024 49152 1024) :=
  pcp105_oddSeg 6 7665 1024 (by decide) 49152 1024 (by decide)
    pcp105_od6_s1_boxes rfl pcp105_od6_s1_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
