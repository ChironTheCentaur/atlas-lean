/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP020Core

/-!
# Parent Odd Continuum Chunk 6 for `[103/200,517/1000]x[127/100,32/25]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp020_od6_s0_0 :
    pcp020_odBoxOk 6
      ⟨112, 113, 16, 41, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp020_od6_s0_1 :
    pcp020_odBoxOk 6
      ⟨113, 114, 16, 41, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp020_od6_s0_2 :
    pcp020_odBoxOk 6
      ⟨228, 229, 32, 41, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp020_od6_s0_3 :
    pcp020_odBoxOk 6
      ⟨229, 230, 32, 41, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp020_od6_s0_4 :
    pcp020_odBoxOk 6
      ⟨230, 231, 32, 41, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp020_od6_s0_5 :
    pcp020_odBoxOk 6
      ⟨231, 232, 32, 41, 14, 1, true⟩ = true := by
  decide +kernel
theorem pcp020_od6_s0_6 :
    pcp020_odBoxOk 6
      ⟨464, 465, 64, 41, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp020_od6_s0_7 :
    pcp020_odBoxOk 6
      ⟨930, 931, 128, 41, 13, 4, true⟩ = true := by
  decide +kernel
theorem pcp020_od6_s0_8 :
    pcp020_odBoxOk 6
      ⟨1862, 1863, 256, 47, 14, 4, true⟩ = true := by
  decide +kernel
theorem pcp020_od6_s0_9 :
    pcp020_odBoxOk 6
      ⟨7452, 7453, 1024, 47, 15, 4, true⟩ = true := by
  decide +kernel
def pcp020_od6_s0_boxes : List OddFastBox :=
  [⟨112, 113, 16, 41, 10, 1, true⟩, ⟨113, 114, 16, 41, 11, 1, true⟩,
   ⟨228, 229, 32, 41, 11, 1, true⟩, ⟨229, 230, 32, 41, 11, 1, true⟩,
   ⟨230, 231, 32, 41, 11, 1, true⟩, ⟨231, 232, 32, 41, 14, 1, true⟩,
   ⟨464, 465, 64, 41, 13, 1, true⟩, ⟨930, 931, 128, 41, 13, 4, true⟩,
   ⟨1862, 1863, 256, 47, 14, 4, true⟩, ⟨7452, 7453, 1024, 47, 15, 4, true⟩]
theorem pcp020_od6_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp020_pPos pcp020_pNeg pcp020_pPosCol pcp020_pNegCol
      515 517 1270 1280 1000 6 48 1 7453 1024 112 16 pcp020_od6_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp020_od6_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od6_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od6_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od6_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od6_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od6_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od6_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od6_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od6_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od6_s0_9 <|
  checkOddSegFast_nil (by decide)

theorem pcp020_od6_s0 :
    OnRect 515 517 1270 1280 1000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp020_alpha 48 1 6
        112 16 7453 1024) :=
  pcp020_oddSeg 6 112 16 (by decide) 7453 1024 (by decide)
    pcp020_od6_s0_boxes rfl pcp020_od6_s0_ok

theorem pcp020_od6_s1_0 :
    pcp020_odBoxOk 6
      ⟨7773, 7775, 1024, 47, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp020_od6_s1_1 :
    pcp020_odBoxOk 6
      ⟨7775, 7779, 1024, 47, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp020_od6_s1_2 :
    pcp020_odBoxOk 6
      ⟨7779, 7787, 1024, 41, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp020_od6_s1_3 :
    pcp020_odBoxOk 6
      ⟨7787, 7803, 1024, 41, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp020_od6_s1_4 :
    pcp020_odBoxOk 6
      ⟨7803, 7835, 1024, 41, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp020_od6_s1_5 :
    pcp020_odBoxOk 6
      ⟨7835, 7867, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp020_od6_s1_6 :
    pcp020_odBoxOk 6
      ⟨7867, 7899, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp020_od6_s1_7 :
    pcp020_odBoxOk 6
      ⟨7899, 7931, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp020_od6_s1_8 :
    pcp020_odBoxOk 6
      ⟨7931, 7995, 1024, 41, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp020_od6_s1_9 :
    pcp020_odBoxOk 6
      ⟨7995, 8059, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp020_od6_s1_10 :
    pcp020_odBoxOk 6
      ⟨8059, 8123, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp020_od6_s1_11 :
    pcp020_odBoxOk 6
      ⟨8123, 8187, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp020_od6_s1_12 :
    pcp020_odBoxOk 6
      ⟨8187, 8251, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp020_od6_s1_13 :
    pcp020_odBoxOk 6
      ⟨8251, 8315, 1024, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp020_od6_s1_14 :
    pcp020_odBoxOk 6
      ⟨8315, 8443, 1024, 40, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp020_od6_s1_15 :
    pcp020_odBoxOk 6
      ⟨8443, 8571, 1024, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp020_od6_s1_16 :
    pcp020_odBoxOk 6
      ⟨8571, 8699, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp020_od6_s1_17 :
    pcp020_odBoxOk 6
      ⟨8699, 8827, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp020_od6_s1_18 :
    pcp020_odBoxOk 6
      ⟨8827, 8955, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp020_od6_s1_19 :
    pcp020_odBoxOk 6
      ⟨8955, 9083, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp020_od6_s1_20 :
    pcp020_odBoxOk 6
      ⟨9083, 9211, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp020_od6_s1_21 :
    pcp020_odBoxOk 6
      ⟨9211, 9339, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp020_od6_s1_22 :
    pcp020_odBoxOk 6
      ⟨9339, 9595, 1024, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp020_od6_s1_23 :
    pcp020_odBoxOk 6
      ⟨9595, 9851, 1024, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp020_od6_s1_24 :
    pcp020_odBoxOk 6
      ⟨9851, 10107, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp020_od6_s1_25 :
    pcp020_odBoxOk 6
      ⟨10107, 10363, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp020_od6_s1_26 :
    pcp020_odBoxOk 6
      ⟨10363, 10619, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp020_od6_s1_27 :
    pcp020_odBoxOk 6
      ⟨10619, 10875, 1024, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp020_od6_s1_28 :
    pcp020_odBoxOk 6
      ⟨10875, 11131, 1024, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp020_od6_s1_29 :
    pcp020_odBoxOk 6
      ⟨11131, 11643, 1024, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp020_od6_s1_30 :
    pcp020_odBoxOk 6
      ⟨11643, 12155, 1024, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp020_od6_s1_31 :
    pcp020_odBoxOk 6
      ⟨12155, 12667, 1024, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp020_od6_s1_32 :
    pcp020_odBoxOk 6
      ⟨12667, 13179, 1024, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp020_od6_s1_33 :
    pcp020_odBoxOk 6
      ⟨13179, 13691, 1024, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp020_od6_s1_34 :
    pcp020_odBoxOk 6
      ⟨13691, 14203, 1024, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp020_od6_s1_35 :
    pcp020_odBoxOk 6
      ⟨14203, 14715, 1024, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp020_od6_s1_36 :
    pcp020_odBoxOk 6
      ⟨14715, 15739, 1024, 34, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp020_od6_s1_37 :
    pcp020_odBoxOk 6
      ⟨15739, 16763, 1024, 33, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp020_od6_s1_38 :
    pcp020_odBoxOk 6
      ⟨16763, 17787, 1024, 32, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp020_od6_s1_39 :
    pcp020_odBoxOk 6
      ⟨17787, 18811, 1024, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp020_od6_s1_40 :
    pcp020_odBoxOk 6
      ⟨18811, 19835, 1024, 30, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp020_od6_s1_41 :
    pcp020_odBoxOk 6
      ⟨19835, 20859, 1024, 29, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp020_od6_s1_42 :
    pcp020_odBoxOk 6
      ⟨20859, 21883, 1024, 28, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp020_od6_s1_43 :
    pcp020_odBoxOk 6
      ⟨21883, 23931, 1024, 27, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp020_od6_s1_44 :
    pcp020_odBoxOk 6
      ⟨23931, 25979, 1024, 25, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp020_od6_s1_45 :
    pcp020_odBoxOk 6
      ⟨25979, 28027, 1024, 23, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp020_od6_s1_46 :
    pcp020_odBoxOk 6
      ⟨28027, 30075, 1024, 21, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp020_od6_s1_47 :
    pcp020_odBoxOk 6
      ⟨30075, 32123, 1024, 19, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp020_od6_s1_48 :
    pcp020_odBoxOk 6
      ⟨32123, 34171, 1024, 17, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp020_od6_s1_49 :
    pcp020_odBoxOk 6
      ⟨34171, 36219, 1024, 15, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp020_od6_s1_50 :
    pcp020_odBoxOk 6
      ⟨36219, 40315, 1024, 13, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp020_od6_s1_51 :
    pcp020_odBoxOk 6
      ⟨40315, 44411, 1024, 9, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp020_od6_s1_52 :
    pcp020_odBoxOk 6
      ⟨44411, 48507, 1024, 5, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp020_od6_s1_53 :
    pcp020_odBoxOk 6
      ⟨48507, 49152, 1024, 1, 1, 0, false⟩ = true := by
  decide +kernel
def pcp020_od6_s1_boxes : List OddFastBox :=
  [⟨7773, 7775, 1024, 47, 13, 1, false⟩, ⟨7775, 7779, 1024, 47, 13, 1, false⟩,
   ⟨7779, 7787, 1024, 41, 13, 1, false⟩, ⟨7787, 7803, 1024, 41, 12, 1, false⟩,
   ⟨7803, 7835, 1024, 41, 13, 1, false⟩, ⟨7835, 7867, 1024, 41, 11, 1, false⟩,
   ⟨7867, 7899, 1024, 41, 11, 1, false⟩, ⟨7899, 7931, 1024, 41, 10, 1, false⟩,
   ⟨7931, 7995, 1024, 41, 12, 1, false⟩, ⟨7995, 8059, 1024, 41, 10, 1, false⟩,
   ⟨8059, 8123, 1024, 41, 9, 1, false⟩, ⟨8123, 8187, 1024, 41, 9, 1, false⟩,
   ⟨8187, 8251, 1024, 41, 9, 1, false⟩, ⟨8251, 8315, 1024, 40, 9, 1, false⟩,
   ⟨8315, 8443, 1024, 40, 11, 1, false⟩, ⟨8443, 8571, 1024, 40, 9, 1, false⟩,
   ⟨8571, 8699, 1024, 40, 8, 1, false⟩, ⟨8699, 8827, 1024, 40, 8, 1, false⟩,
   ⟨8827, 8955, 1024, 40, 8, 1, false⟩, ⟨8955, 9083, 1024, 40, 7, 1, false⟩,
   ⟨9083, 9211, 1024, 40, 7, 1, false⟩, ⟨9211, 9339, 1024, 40, 7, 1, false⟩,
   ⟨9339, 9595, 1024, 39, 9, 1, false⟩, ⟨9595, 9851, 1024, 39, 8, 1, false⟩,
   ⟨9851, 10107, 1024, 39, 7, 1, false⟩, ⟨10107, 10363, 1024, 39, 7, 1, false⟩,
   ⟨10363, 10619, 1024, 38, 7, 1, false⟩, ⟨10619, 10875, 1024, 38, 6, 1, false⟩,
   ⟨10875, 11131, 1024, 38, 6, 1, false⟩, ⟨11131, 11643, 1024, 38, 9, 1, false⟩,
   ⟨11643, 12155, 1024, 37, 7, 1, false⟩, ⟨12155, 12667, 1024, 37, 7, 1, false⟩,
   ⟨12667, 13179, 1024, 36, 6, 1, false⟩, ⟨13179, 13691, 1024, 36, 6, 1, false⟩,
   ⟨13691, 14203, 1024, 35, 5, 1, false⟩, ⟨14203, 14715, 1024, 35, 5, 1, false⟩,
   ⟨14715, 15739, 1024, 34, 8, 1, false⟩, ⟨15739, 16763, 1024, 33, 6, 1, false⟩,
   ⟨16763, 17787, 1024, 32, 6, 1, false⟩, ⟨17787, 18811, 1024, 31, 5, 1, false⟩,
   ⟨18811, 19835, 1024, 30, 5, 1, false⟩, ⟨19835, 20859, 1024, 29, 6, 0, false⟩,
   ⟨20859, 21883, 1024, 28, 5, 0, false⟩, ⟨21883, 23931, 1024, 27, 7, 1, false⟩,
   ⟨23931, 25979, 1024, 25, 6, 0, false⟩, ⟨25979, 28027, 1024, 23, 6, 0, false⟩,
   ⟨28027, 30075, 1024, 21, 5, 0, false⟩, ⟨30075, 32123, 1024, 19, 5, 0, false⟩,
   ⟨32123, 34171, 1024, 17, 5, 0, false⟩, ⟨34171, 36219, 1024, 15, 5, 0, false⟩,
   ⟨36219, 40315, 1024, 13, 7, 0, false⟩, ⟨40315, 44411, 1024, 9, 6, 0, false⟩,
   ⟨44411, 48507, 1024, 5, 4, 0, false⟩, ⟨48507, 49152, 1024, 1, 1, 0, false⟩]
theorem pcp020_od6_s1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp020_pPos pcp020_pNeg pcp020_pPosCol pcp020_pNegCol
      515 517 1270 1280 1000 6 48 1 49152 1024 7773 1024 pcp020_od6_s1_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp020_od6_s1_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od6_s1_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od6_s1_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od6_s1_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od6_s1_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od6_s1_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od6_s1_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od6_s1_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od6_s1_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od6_s1_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od6_s1_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od6_s1_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od6_s1_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od6_s1_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od6_s1_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od6_s1_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od6_s1_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od6_s1_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od6_s1_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od6_s1_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od6_s1_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od6_s1_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od6_s1_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od6_s1_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od6_s1_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od6_s1_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od6_s1_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od6_s1_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od6_s1_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od6_s1_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od6_s1_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od6_s1_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od6_s1_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od6_s1_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od6_s1_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od6_s1_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od6_s1_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od6_s1_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od6_s1_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od6_s1_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od6_s1_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od6_s1_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od6_s1_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od6_s1_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od6_s1_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od6_s1_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od6_s1_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od6_s1_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od6_s1_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od6_s1_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od6_s1_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od6_s1_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od6_s1_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od6_s1_53 <|
  checkOddSegFast_nil (by decide)

theorem pcp020_od6_s1 :
    OnRect 515 517 1270 1280 1000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp020_alpha 48 1 6
        7773 1024 49152 1024) :=
  pcp020_oddSeg 6 7773 1024 (by decide) 49152 1024 (by decide)
    pcp020_od6_s1_boxes rfl pcp020_od6_s1_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
