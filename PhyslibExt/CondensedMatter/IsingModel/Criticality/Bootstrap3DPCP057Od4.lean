/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP057Core

/-!
# Parent Odd Continuum Chunk 4 for `[103/200,517/1000]x[31/25,5/4]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp057_od4_s0_0 :
    pcp057_odBoxOk 4
      ⟨80, 81, 16, 43, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp057_od4_s0_1 :
    pcp057_odBoxOk 4
      ⟨81, 82, 16, 43, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp057_od4_s0_2 :
    pcp057_odBoxOk 4
      ⟨82, 83, 16, 43, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp057_od4_s0_3 :
    pcp057_odBoxOk 4
      ⟨83, 84, 16, 43, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp057_od4_s0_4 :
    pcp057_odBoxOk 4
      ⟨84, 85, 16, 43, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp057_od4_s0_5 :
    pcp057_odBoxOk 4
      ⟨85, 86, 16, 43, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp057_od4_s0_6 :
    pcp057_odBoxOk 4
      ⟨86, 87, 16, 43, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp057_od4_s0_7 :
    pcp057_odBoxOk 4
      ⟨87, 88, 16, 43, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp057_od4_s0_8 :
    pcp057_odBoxOk 4
      ⟨176, 177, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp057_od4_s0_9 :
    pcp057_odBoxOk 4
      ⟨177, 178, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp057_od4_s0_10 :
    pcp057_odBoxOk 4
      ⟨178, 179, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp057_od4_s0_11 :
    pcp057_odBoxOk 4
      ⟨179, 180, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp057_od4_s0_12 :
    pcp057_odBoxOk 4
      ⟨180, 181, 32, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp057_od4_s0_13 :
    pcp057_odBoxOk 4
      ⟨362, 363, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp057_od4_s0_14 :
    pcp057_odBoxOk 4
      ⟨363, 364, 64, 43, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp057_od4_s0_15 :
    pcp057_odBoxOk 4
      ⟨1456, 1457, 256, 49, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp057_od4_s0_16 :
    pcp057_odBoxOk 4
      ⟨2914, 2915, 512, 49, 16, 1, false⟩ = true := by
  decide +kernel
theorem pcp057_od4_s0_17 :
    pcp057_odBoxOk 4
      ⟨5830, 5831, 1024, 49, 16, 2, false⟩ = true := by
  decide +kernel
def pcp057_od4_s0_boxes : List OddFastBox :=
  [⟨80, 81, 16, 43, 10, 1, true⟩, ⟨81, 82, 16, 43, 10, 1, true⟩, ⟨82, 83, 16, 43, 10, 1, true⟩,
   ⟨83, 84, 16, 43, 10, 1, true⟩, ⟨84, 85, 16, 43, 10, 1, true⟩, ⟨85, 86, 16, 43, 10, 1, true⟩,
   ⟨86, 87, 16, 43, 11, 1, true⟩, ⟨87, 88, 16, 43, 11, 1, true⟩, ⟨176, 177, 32, 43, 11, 1, false⟩,
   ⟨177, 178, 32, 43, 11, 1, false⟩, ⟨178, 179, 32, 43, 11, 1, false⟩,
   ⟨179, 180, 32, 43, 12, 1, false⟩, ⟨180, 181, 32, 43, 13, 1, false⟩,
   ⟨362, 363, 64, 43, 13, 1, false⟩, ⟨363, 364, 64, 43, 15, 1, false⟩,
   ⟨1456, 1457, 256, 49, 14, 1, false⟩, ⟨2914, 2915, 512, 49, 16, 1, false⟩,
   ⟨5830, 5831, 1024, 49, 16, 2, false⟩]
theorem pcp057_od4_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp057_pPos pcp057_pNeg pcp057_pPosCol pcp057_pNegCol
      515 517 1240 1250 1000 4 48 1 5831 1024 80 16 pcp057_od4_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp057_od4_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp057_od4_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp057_od4_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp057_od4_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp057_od4_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp057_od4_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp057_od4_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp057_od4_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp057_od4_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp057_od4_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp057_od4_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp057_od4_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp057_od4_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp057_od4_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp057_od4_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp057_od4_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp057_od4_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp057_od4_s0_17 <|
  checkOddSegFast_nil (by decide)

theorem pcp057_od4_s0 :
    OnRect 515 517 1240 1250 1000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp057_alpha 48 1 4
        80 16 5831 1024) :=
  pcp057_oddSeg 4 80 16 (by decide) 5831 1024 (by decide)
    pcp057_od4_s0_boxes rfl pcp057_od4_s0_ok

theorem pcp057_od4_s1_0 :
    pcp057_odBoxOk 4
      ⟨6167, 6169, 1024, 48, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp057_od4_s1_1 :
    pcp057_odBoxOk 4
      ⟨6169, 6173, 1024, 48, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp057_od4_s1_2 :
    pcp057_odBoxOk 4
      ⟨6173, 6181, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp057_od4_s1_3 :
    pcp057_odBoxOk 4
      ⟨6181, 6197, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp057_od4_s1_4 :
    pcp057_odBoxOk 4
      ⟨6197, 6229, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp057_od4_s1_5 :
    pcp057_odBoxOk 4
      ⟨6229, 6261, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp057_od4_s1_6 :
    pcp057_odBoxOk 4
      ⟨6261, 6325, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp057_od4_s1_7 :
    pcp057_odBoxOk 4
      ⟨6325, 6389, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp057_od4_s1_8 :
    pcp057_odBoxOk 4
      ⟨6389, 6453, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp057_od4_s1_9 :
    pcp057_odBoxOk 4
      ⟨6453, 6517, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp057_od4_s1_10 :
    pcp057_odBoxOk 4
      ⟨6517, 6581, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp057_od4_s1_11 :
    pcp057_odBoxOk 4
      ⟨6581, 6709, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp057_od4_s1_12 :
    pcp057_odBoxOk 4
      ⟨6709, 6837, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp057_od4_s1_13 :
    pcp057_odBoxOk 4
      ⟨6837, 6965, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp057_od4_s1_14 :
    pcp057_odBoxOk 4
      ⟨6965, 7093, 1024, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp057_od4_s1_15 :
    pcp057_odBoxOk 4
      ⟨7093, 7221, 1024, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp057_od4_s1_16 :
    pcp057_odBoxOk 4
      ⟨7221, 7349, 1024, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp057_od4_s1_17 :
    pcp057_odBoxOk 4
      ⟨7349, 7477, 1024, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp057_od4_s1_18 :
    pcp057_odBoxOk 4
      ⟨7477, 7733, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp057_od4_s1_19 :
    pcp057_odBoxOk 4
      ⟨7733, 7989, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp057_od4_s1_20 :
    pcp057_odBoxOk 4
      ⟨7989, 8245, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp057_od4_s1_21 :
    pcp057_odBoxOk 4
      ⟨8245, 8501, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp057_od4_s1_22 :
    pcp057_odBoxOk 4
      ⟨8501, 8757, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp057_od4_s1_23 :
    pcp057_odBoxOk 4
      ⟨8757, 9013, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp057_od4_s1_24 :
    pcp057_odBoxOk 4
      ⟨9013, 9269, 1024, 40, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp057_od4_s1_25 :
    pcp057_odBoxOk 4
      ⟨9269, 9525, 1024, 39, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp057_od4_s1_26 :
    pcp057_odBoxOk 4
      ⟨9525, 9781, 1024, 39, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp057_od4_s1_27 :
    pcp057_odBoxOk 4
      ⟨9781, 10293, 1024, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp057_od4_s1_28 :
    pcp057_odBoxOk 4
      ⟨10293, 10805, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp057_od4_s1_29 :
    pcp057_odBoxOk 4
      ⟨10805, 11317, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp057_od4_s1_30 :
    pcp057_odBoxOk 4
      ⟨11317, 11829, 1024, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp057_od4_s1_31 :
    pcp057_odBoxOk 4
      ⟨11829, 12341, 1024, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp057_od4_s1_32 :
    pcp057_odBoxOk 4
      ⟨12341, 12853, 1024, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp057_od4_s1_33 :
    pcp057_odBoxOk 4
      ⟨12853, 13365, 1024, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp057_od4_s1_34 :
    pcp057_odBoxOk 4
      ⟨13365, 13877, 1024, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp057_od4_s1_35 :
    pcp057_odBoxOk 4
      ⟨13877, 14901, 1024, 35, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp057_od4_s1_36 :
    pcp057_odBoxOk 4
      ⟨14901, 15925, 1024, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp057_od4_s1_37 :
    pcp057_odBoxOk 4
      ⟨15925, 16949, 1024, 33, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp057_od4_s1_38 :
    pcp057_odBoxOk 4
      ⟨16949, 17973, 1024, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp057_od4_s1_39 :
    pcp057_odBoxOk 4
      ⟨17973, 18997, 1024, 31, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp057_od4_s1_40 :
    pcp057_odBoxOk 4
      ⟨18997, 20021, 1024, 30, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp057_od4_s1_41 :
    pcp057_odBoxOk 4
      ⟨20021, 21045, 1024, 29, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp057_od4_s1_42 :
    pcp057_odBoxOk 4
      ⟨21045, 23093, 1024, 28, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp057_od4_s1_43 :
    pcp057_odBoxOk 4
      ⟨23093, 25141, 1024, 26, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp057_od4_s1_44 :
    pcp057_odBoxOk 4
      ⟨25141, 27189, 1024, 24, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp057_od4_s1_45 :
    pcp057_odBoxOk 4
      ⟨27189, 29237, 1024, 22, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp057_od4_s1_46 :
    pcp057_odBoxOk 4
      ⟨29237, 31285, 1024, 20, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp057_od4_s1_47 :
    pcp057_odBoxOk 4
      ⟨31285, 33333, 1024, 18, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp057_od4_s1_48 :
    pcp057_odBoxOk 4
      ⟨33333, 35381, 1024, 16, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp057_od4_s1_49 :
    pcp057_odBoxOk 4
      ⟨35381, 39477, 1024, 14, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp057_od4_s1_50 :
    pcp057_odBoxOk 4
      ⟨39477, 43573, 1024, 10, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp057_od4_s1_51 :
    pcp057_odBoxOk 4
      ⟨43573, 47669, 1024, 6, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp057_od4_s1_52 :
    pcp057_odBoxOk 4
      ⟨47669, 49152, 1024, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp057_od4_s1_boxes : List OddFastBox :=
  [⟨6167, 6169, 1024, 48, 12, 1, false⟩, ⟨6169, 6173, 1024, 48, 12, 1, false⟩,
   ⟨6173, 6181, 1024, 42, 12, 1, false⟩, ⟨6181, 6197, 1024, 42, 12, 1, false⟩,
   ⟨6197, 6229, 1024, 42, 12, 1, false⟩, ⟨6229, 6261, 1024, 42, 11, 1, false⟩,
   ⟨6261, 6325, 1024, 42, 13, 1, false⟩, ⟨6325, 6389, 1024, 42, 11, 1, false⟩,
   ⟨6389, 6453, 1024, 42, 10, 1, false⟩, ⟨6453, 6517, 1024, 42, 9, 1, false⟩,
   ⟨6517, 6581, 1024, 42, 9, 1, false⟩, ⟨6581, 6709, 1024, 42, 11, 1, false⟩,
   ⟨6709, 6837, 1024, 42, 9, 1, false⟩, ⟨6837, 6965, 1024, 42, 9, 1, false⟩,
   ⟨6965, 7093, 1024, 42, 8, 1, false⟩, ⟨7093, 7221, 1024, 42, 8, 1, false⟩,
   ⟨7221, 7349, 1024, 41, 7, 1, false⟩, ⟨7349, 7477, 1024, 41, 7, 1, false⟩,
   ⟨7477, 7733, 1024, 41, 10, 1, false⟩, ⟨7733, 7989, 1024, 41, 8, 1, false⟩,
   ⟨7989, 8245, 1024, 41, 8, 1, false⟩, ⟨8245, 8501, 1024, 40, 7, 1, false⟩,
   ⟨8501, 8757, 1024, 40, 7, 1, false⟩, ⟨8757, 9013, 1024, 40, 7, 1, false⟩,
   ⟨9013, 9269, 1024, 40, 6, 1, false⟩, ⟨9269, 9525, 1024, 39, 6, 1, false⟩,
   ⟨9525, 9781, 1024, 39, 6, 1, false⟩, ⟨9781, 10293, 1024, 39, 8, 1, false⟩,
   ⟨10293, 10805, 1024, 38, 7, 1, false⟩, ⟨10805, 11317, 1024, 38, 7, 1, false⟩,
   ⟨11317, 11829, 1024, 37, 6, 1, false⟩, ⟨11829, 12341, 1024, 37, 6, 1, false⟩,
   ⟨12341, 12853, 1024, 36, 5, 1, false⟩, ⟨12853, 13365, 1024, 36, 5, 1, false⟩,
   ⟨13365, 13877, 1024, 35, 5, 1, false⟩, ⟨13877, 14901, 1024, 35, 7, 1, false⟩,
   ⟨14901, 15925, 1024, 34, 6, 1, false⟩, ⟨15925, 16949, 1024, 33, 6, 1, false⟩,
   ⟨16949, 17973, 1024, 32, 5, 1, false⟩, ⟨17973, 18997, 1024, 31, 7, 0, false⟩,
   ⟨18997, 20021, 1024, 30, 6, 0, false⟩, ⟨20021, 21045, 1024, 29, 5, 0, false⟩,
   ⟨21045, 23093, 1024, 28, 7, 1, false⟩, ⟨23093, 25141, 1024, 26, 6, 0, false⟩,
   ⟨25141, 27189, 1024, 24, 6, 0, false⟩, ⟨27189, 29237, 1024, 22, 5, 0, false⟩,
   ⟨29237, 31285, 1024, 20, 5, 0, false⟩, ⟨31285, 33333, 1024, 18, 5, 0, false⟩,
   ⟨33333, 35381, 1024, 16, 4, 0, false⟩, ⟨35381, 39477, 1024, 14, 7, 0, false⟩,
   ⟨39477, 43573, 1024, 10, 6, 0, false⟩, ⟨43573, 47669, 1024, 6, 5, 0, false⟩,
   ⟨47669, 49152, 1024, 2, 2, 0, false⟩]
theorem pcp057_od4_s1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp057_pPos pcp057_pNeg pcp057_pPosCol pcp057_pNegCol
      515 517 1240 1250 1000 4 48 1 49152 1024 6167 1024 pcp057_od4_s1_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp057_od4_s1_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp057_od4_s1_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp057_od4_s1_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp057_od4_s1_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp057_od4_s1_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp057_od4_s1_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp057_od4_s1_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp057_od4_s1_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp057_od4_s1_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp057_od4_s1_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp057_od4_s1_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp057_od4_s1_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp057_od4_s1_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp057_od4_s1_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp057_od4_s1_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp057_od4_s1_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp057_od4_s1_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp057_od4_s1_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp057_od4_s1_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp057_od4_s1_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp057_od4_s1_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp057_od4_s1_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp057_od4_s1_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp057_od4_s1_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp057_od4_s1_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp057_od4_s1_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp057_od4_s1_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp057_od4_s1_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp057_od4_s1_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp057_od4_s1_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp057_od4_s1_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp057_od4_s1_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp057_od4_s1_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp057_od4_s1_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp057_od4_s1_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp057_od4_s1_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp057_od4_s1_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp057_od4_s1_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp057_od4_s1_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp057_od4_s1_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp057_od4_s1_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp057_od4_s1_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp057_od4_s1_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp057_od4_s1_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp057_od4_s1_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp057_od4_s1_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp057_od4_s1_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp057_od4_s1_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp057_od4_s1_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp057_od4_s1_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp057_od4_s1_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp057_od4_s1_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp057_od4_s1_52 <|
  checkOddSegFast_nil (by decide)

theorem pcp057_od4_s1 :
    OnRect 515 517 1240 1250 1000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp057_alpha 48 1 4
        6167 1024 49152 1024) :=
  pcp057_oddSeg 4 6167 1024 (by decide) 49152 1024 (by decide)
    pcp057_od4_s1_boxes rfl pcp057_od4_s1_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
