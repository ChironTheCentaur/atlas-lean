/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP101Core

/-!
# Parent Odd Continuum Chunk 5 for `[64/125,1027/2000]x[33/25,133/100]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp101_od5_s0_0 :
    pcp101_odBoxOk 5
      ⟨96, 97, 16, 42, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp101_od5_s0_1 :
    pcp101_odBoxOk 5
      ⟨97, 98, 16, 42, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp101_od5_s0_2 :
    pcp101_odBoxOk 5
      ⟨98, 99, 16, 42, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp101_od5_s0_3 :
    pcp101_odBoxOk 5
      ⟨99, 100, 16, 42, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp101_od5_s0_4 :
    pcp101_odBoxOk 5
      ⟨200, 201, 32, 42, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp101_od5_s0_5 :
    pcp101_odBoxOk 5
      ⟨201, 202, 32, 42, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp101_od5_s0_6 :
    pcp101_odBoxOk 5
      ⟨202, 203, 32, 42, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp101_od5_s0_7 :
    pcp101_odBoxOk 5
      ⟨203, 204, 32, 42, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp101_od5_s0_8 :
    pcp101_odBoxOk 5
      ⟨204, 205, 32, 42, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp101_od5_s0_9 :
    pcp101_odBoxOk 5
      ⟨205, 206, 32, 42, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp101_od5_s0_10 :
    pcp101_odBoxOk 5
      ⟨206, 207, 32, 42, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp101_od5_s0_11 :
    pcp101_odBoxOk 5
      ⟨207, 208, 32, 42, 14, 1, true⟩ = true := by
  decide +kernel
theorem pcp101_od5_s0_12 :
    pcp101_odBoxOk 5
      ⟨416, 417, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od5_s0_13 :
    pcp101_odBoxOk 5
      ⟨417, 418, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od5_s0_14 :
    pcp101_odBoxOk 5
      ⟨418, 419, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od5_s0_15 :
    pcp101_odBoxOk 5
      ⟨419, 420, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od5_s0_16 :
    pcp101_odBoxOk 5
      ⟨420, 421, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od5_s0_17 :
    pcp101_odBoxOk 5
      ⟨421, 422, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od5_s0_18 :
    pcp101_odBoxOk 5
      ⟨422, 423, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od5_s0_19 :
    pcp101_odBoxOk 5
      ⟨423, 424, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od5_s0_20 :
    pcp101_odBoxOk 5
      ⟨424, 425, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od5_s0_21 :
    pcp101_odBoxOk 5
      ⟨425, 426, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od5_s0_22 :
    pcp101_odBoxOk 5
      ⟨426, 427, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od5_s0_23 :
    pcp101_odBoxOk 5
      ⟨427, 428, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od5_s0_24 :
    pcp101_odBoxOk 5
      ⟨428, 429, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od5_s0_25 :
    pcp101_odBoxOk 5
      ⟨429, 430, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od5_s0_26 :
    pcp101_odBoxOk 5
      ⟨430, 431, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od5_s0_27 :
    pcp101_odBoxOk 5
      ⟨431, 432, 64, 42, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od5_s0_28 :
    pcp101_odBoxOk 5
      ⟨864, 865, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od5_s0_29 :
    pcp101_odBoxOk 5
      ⟨865, 866, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od5_s0_30 :
    pcp101_odBoxOk 5
      ⟨866, 867, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od5_s0_31 :
    pcp101_odBoxOk 5
      ⟨867, 868, 128, 42, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od5_s0_32 :
    pcp101_odBoxOk 5
      ⟨1736, 1737, 256, 48, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od5_s0_33 :
    pcp101_odBoxOk 5
      ⟨1737, 1738, 256, 48, 15, 2, false⟩ = true := by
  decide +kernel
theorem pcp101_od5_s0_34 :
    pcp101_odBoxOk 5
      ⟨3476, 3477, 512, 48, 16, 2, false⟩ = true := by
  decide +kernel
theorem pcp101_od5_s0_35 :
    pcp101_odBoxOk 5
      ⟨6954, 6955, 1024, 48, 17, 2, false⟩ = true := by
  decide +kernel
def pcp101_od5_s0_boxes : List OddFastBox :=
  [⟨96, 97, 16, 42, 9, 1, true⟩, ⟨97, 98, 16, 42, 10, 1, true⟩, ⟨98, 99, 16, 42, 10, 1, true⟩,
   ⟨99, 100, 16, 42, 12, 1, true⟩, ⟨200, 201, 32, 42, 10, 1, true⟩,
   ⟨201, 202, 32, 42, 11, 1, true⟩, ⟨202, 203, 32, 42, 11, 1, true⟩,
   ⟨203, 204, 32, 42, 11, 1, true⟩, ⟨204, 205, 32, 42, 12, 1, true⟩,
   ⟨205, 206, 32, 42, 12, 1, true⟩, ⟨206, 207, 32, 42, 13, 1, true⟩,
   ⟨207, 208, 32, 42, 14, 1, true⟩, ⟨416, 417, 64, 42, 12, 1, false⟩,
   ⟨417, 418, 64, 42, 12, 1, false⟩, ⟨418, 419, 64, 42, 12, 1, false⟩,
   ⟨419, 420, 64, 42, 12, 1, false⟩, ⟨420, 421, 64, 42, 12, 1, false⟩,
   ⟨421, 422, 64, 42, 12, 1, false⟩, ⟨422, 423, 64, 42, 12, 1, false⟩,
   ⟨423, 424, 64, 42, 12, 1, false⟩, ⟨424, 425, 64, 42, 12, 1, false⟩,
   ⟨425, 426, 64, 42, 12, 1, false⟩, ⟨426, 427, 64, 42, 12, 1, false⟩,
   ⟨427, 428, 64, 42, 12, 1, false⟩, ⟨428, 429, 64, 42, 13, 1, false⟩,
   ⟨429, 430, 64, 42, 13, 1, false⟩, ⟨430, 431, 64, 42, 13, 1, false⟩,
   ⟨431, 432, 64, 42, 14, 1, false⟩, ⟨864, 865, 128, 42, 13, 1, false⟩,
   ⟨865, 866, 128, 42, 13, 1, false⟩, ⟨866, 867, 128, 42, 14, 1, false⟩,
   ⟨867, 868, 128, 42, 15, 1, false⟩, ⟨1736, 1737, 256, 48, 15, 1, false⟩,
   ⟨1737, 1738, 256, 48, 15, 2, false⟩, ⟨3476, 3477, 512, 48, 16, 2, false⟩,
   ⟨6954, 6955, 1024, 48, 17, 2, false⟩]
theorem pcp101_od5_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp101_pPos pcp101_pNeg pcp101_pPosCol pcp101_pNegCol
      1024 1027 2640 2660 2000 5 48 1 6955 1024 96 16 pcp101_od5_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp101_od5_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od5_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od5_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od5_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od5_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od5_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od5_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od5_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od5_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od5_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od5_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od5_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od5_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od5_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od5_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od5_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od5_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od5_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od5_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od5_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od5_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od5_s0_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od5_s0_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od5_s0_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od5_s0_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od5_s0_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od5_s0_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od5_s0_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od5_s0_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od5_s0_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od5_s0_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od5_s0_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od5_s0_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od5_s0_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od5_s0_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od5_s0_35 <|
  checkOddSegFast_nil (by decide)

theorem pcp101_od5_s0 :
    OnRect 1024 1027 2640 2660 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp101_alpha 48 1 5
        96 16 6955 1024) :=
  pcp101_oddSeg 5 96 16 (by decide) 6955 1024 (by decide)
    pcp101_od5_s0_boxes rfl pcp101_od5_s0_ok

theorem pcp101_od5_s1_0 :
    pcp101_odBoxOk 5
      ⟨7547, 7549, 1024, 47, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od5_s1_1 :
    pcp101_odBoxOk 5
      ⟨7549, 7553, 1024, 47, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od5_s1_2 :
    pcp101_odBoxOk 5
      ⟨7553, 7561, 1024, 41, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od5_s1_3 :
    pcp101_odBoxOk 5
      ⟨7561, 7577, 1024, 41, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od5_s1_4 :
    pcp101_odBoxOk 5
      ⟨7577, 7593, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od5_s1_5 :
    pcp101_odBoxOk 5
      ⟨7593, 7625, 1024, 41, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od5_s1_6 :
    pcp101_odBoxOk 5
      ⟨7625, 7657, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od5_s1_7 :
    pcp101_odBoxOk 5
      ⟨7657, 7689, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od5_s1_8 :
    pcp101_odBoxOk 5
      ⟨7689, 7721, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od5_s1_9 :
    pcp101_odBoxOk 5
      ⟨7721, 7753, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od5_s1_10 :
    pcp101_odBoxOk 5
      ⟨7753, 7817, 1024, 41, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od5_s1_11 :
    pcp101_odBoxOk 5
      ⟨7817, 7881, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od5_s1_12 :
    pcp101_odBoxOk 5
      ⟨7881, 7945, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od5_s1_13 :
    pcp101_odBoxOk 5
      ⟨7945, 8009, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od5_s1_14 :
    pcp101_odBoxOk 5
      ⟨8009, 8073, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od5_s1_15 :
    pcp101_odBoxOk 5
      ⟨8073, 8137, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od5_s1_16 :
    pcp101_odBoxOk 5
      ⟨8137, 8201, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od5_s1_17 :
    pcp101_odBoxOk 5
      ⟨8201, 8265, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od5_s1_18 :
    pcp101_odBoxOk 5
      ⟨8265, 8393, 1024, 40, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od5_s1_19 :
    pcp101_odBoxOk 5
      ⟨8393, 8521, 1024, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od5_s1_20 :
    pcp101_odBoxOk 5
      ⟨8521, 8649, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od5_s1_21 :
    pcp101_odBoxOk 5
      ⟨8649, 8777, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od5_s1_22 :
    pcp101_odBoxOk 5
      ⟨8777, 8905, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od5_s1_23 :
    pcp101_odBoxOk 5
      ⟨8905, 9033, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od5_s1_24 :
    pcp101_odBoxOk 5
      ⟨9033, 9161, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od5_s1_25 :
    pcp101_odBoxOk 5
      ⟨9161, 9289, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od5_s1_26 :
    pcp101_odBoxOk 5
      ⟨9289, 9417, 1024, 39, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od5_s1_27 :
    pcp101_odBoxOk 5
      ⟨9417, 9545, 1024, 39, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od5_s1_28 :
    pcp101_odBoxOk 5
      ⟨9545, 9673, 1024, 39, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od5_s1_29 :
    pcp101_odBoxOk 5
      ⟨9673, 9929, 1024, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od5_s1_30 :
    pcp101_odBoxOk 5
      ⟨9929, 10185, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od5_s1_31 :
    pcp101_odBoxOk 5
      ⟨10185, 10441, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od5_s1_32 :
    pcp101_odBoxOk 5
      ⟨10441, 10697, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od5_s1_33 :
    pcp101_odBoxOk 5
      ⟨10697, 10953, 1024, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od5_s1_34 :
    pcp101_odBoxOk 5
      ⟨10953, 11209, 1024, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od5_s1_35 :
    pcp101_odBoxOk 5
      ⟨11209, 11465, 1024, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od5_s1_36 :
    pcp101_odBoxOk 5
      ⟨11465, 11721, 1024, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od5_s1_37 :
    pcp101_odBoxOk 5
      ⟨11721, 11977, 1024, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od5_s1_38 :
    pcp101_odBoxOk 5
      ⟨11977, 12233, 1024, 37, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od5_s1_39 :
    pcp101_odBoxOk 5
      ⟨12233, 12489, 1024, 37, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od5_s1_40 :
    pcp101_odBoxOk 5
      ⟨12489, 12745, 1024, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od5_s1_41 :
    pcp101_odBoxOk 5
      ⟨12745, 13001, 1024, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od5_s1_42 :
    pcp101_odBoxOk 5
      ⟨13001, 13257, 1024, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od5_s1_43 :
    pcp101_odBoxOk 5
      ⟨13257, 13769, 1024, 36, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od5_s1_44 :
    pcp101_odBoxOk 5
      ⟨13769, 14281, 1024, 35, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od5_s1_45 :
    pcp101_odBoxOk 5
      ⟨14281, 14793, 1024, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od5_s1_46 :
    pcp101_odBoxOk 5
      ⟨14793, 15305, 1024, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od5_s1_47 :
    pcp101_odBoxOk 5
      ⟨15305, 15817, 1024, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od5_s1_48 :
    pcp101_odBoxOk 5
      ⟨15817, 16329, 1024, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od5_s1_49 :
    pcp101_odBoxOk 5
      ⟨16329, 16841, 1024, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od5_s1_50 :
    pcp101_odBoxOk 5
      ⟨16841, 17353, 1024, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od5_s1_51 :
    pcp101_odBoxOk 5
      ⟨17353, 17865, 1024, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od5_s1_52 :
    pcp101_odBoxOk 5
      ⟨17865, 18377, 1024, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od5_s1_53 :
    pcp101_odBoxOk 5
      ⟨18377, 18889, 1024, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od5_s1_54 :
    pcp101_odBoxOk 5
      ⟨18889, 19401, 1024, 30, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp101_od5_s1_55 :
    pcp101_odBoxOk 5
      ⟨19401, 19913, 1024, 30, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp101_od5_s1_56 :
    pcp101_odBoxOk 5
      ⟨19913, 20425, 1024, 29, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp101_od5_s1_57 :
    pcp101_odBoxOk 5
      ⟨20425, 21449, 1024, 29, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od5_s1_58 :
    pcp101_odBoxOk 5
      ⟨21449, 22473, 1024, 28, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od5_s1_59 :
    pcp101_odBoxOk 5
      ⟨22473, 23497, 1024, 27, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od5_s1_60 :
    pcp101_odBoxOk 5
      ⟨23497, 24521, 1024, 26, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp101_od5_s1_61 :
    pcp101_odBoxOk 5
      ⟨24521, 25545, 1024, 25, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp101_od5_s1_62 :
    pcp101_odBoxOk 5
      ⟨25545, 26569, 1024, 24, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp101_od5_s1_63 :
    pcp101_odBoxOk 5
      ⟨26569, 27593, 1024, 23, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp101_od5_s1_64 :
    pcp101_odBoxOk 5
      ⟨27593, 28617, 1024, 22, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp101_od5_s1_65 :
    pcp101_odBoxOk 5
      ⟨28617, 29641, 1024, 21, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp101_od5_s1_66 :
    pcp101_odBoxOk 5
      ⟨29641, 30665, 1024, 20, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp101_od5_s1_67 :
    pcp101_odBoxOk 5
      ⟨30665, 31689, 1024, 19, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp101_od5_s1_68 :
    pcp101_odBoxOk 5
      ⟨31689, 32713, 1024, 18, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp101_od5_s1_69 :
    pcp101_odBoxOk 5
      ⟨32713, 34761, 1024, 17, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od5_s1_70 :
    pcp101_odBoxOk 5
      ⟨34761, 36809, 1024, 15, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp101_od5_s1_71 :
    pcp101_odBoxOk 5
      ⟨36809, 38857, 1024, 13, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp101_od5_s1_72 :
    pcp101_odBoxOk 5
      ⟨38857, 40905, 1024, 11, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp101_od5_s1_73 :
    pcp101_odBoxOk 5
      ⟨40905, 42953, 1024, 9, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp101_od5_s1_74 :
    pcp101_odBoxOk 5
      ⟨42953, 45001, 1024, 7, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp101_od5_s1_75 :
    pcp101_odBoxOk 5
      ⟨45001, 47049, 1024, 5, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp101_od5_s1_76 :
    pcp101_odBoxOk 5
      ⟨47049, 49152, 1024, 3, 3, 0, false⟩ = true := by
  decide +kernel
def pcp101_od5_s1_boxes : List OddFastBox :=
  [⟨7547, 7549, 1024, 47, 13, 1, false⟩, ⟨7549, 7553, 1024, 47, 13, 1, false⟩,
   ⟨7553, 7561, 1024, 41, 12, 1, false⟩, ⟨7561, 7577, 1024, 41, 12, 1, false⟩,
   ⟨7577, 7593, 1024, 41, 11, 1, false⟩, ⟨7593, 7625, 1024, 41, 12, 1, false⟩,
   ⟨7625, 7657, 1024, 41, 11, 1, false⟩, ⟨7657, 7689, 1024, 41, 10, 1, false⟩,
   ⟨7689, 7721, 1024, 41, 10, 1, false⟩, ⟨7721, 7753, 1024, 41, 10, 1, false⟩,
   ⟨7753, 7817, 1024, 41, 13, 1, false⟩, ⟨7817, 7881, 1024, 41, 10, 1, false⟩,
   ⟨7881, 7945, 1024, 41, 9, 1, false⟩, ⟨7945, 8009, 1024, 41, 9, 1, false⟩,
   ⟨8009, 8073, 1024, 41, 9, 1, false⟩, ⟨8073, 8137, 1024, 41, 8, 1, false⟩,
   ⟨8137, 8201, 1024, 41, 8, 1, false⟩, ⟨8201, 8265, 1024, 40, 8, 1, false⟩,
   ⟨8265, 8393, 1024, 40, 12, 1, false⟩, ⟨8393, 8521, 1024, 40, 9, 1, false⟩,
   ⟨8521, 8649, 1024, 40, 8, 1, false⟩, ⟨8649, 8777, 1024, 40, 8, 1, false⟩,
   ⟨8777, 8905, 1024, 40, 7, 1, false⟩, ⟨8905, 9033, 1024, 40, 7, 1, false⟩,
   ⟨9033, 9161, 1024, 40, 7, 1, false⟩, ⟨9161, 9289, 1024, 40, 7, 1, false⟩,
   ⟨9289, 9417, 1024, 39, 6, 1, false⟩, ⟨9417, 9545, 1024, 39, 6, 1, false⟩,
   ⟨9545, 9673, 1024, 39, 6, 1, false⟩, ⟨9673, 9929, 1024, 39, 9, 1, false⟩,
   ⟨9929, 10185, 1024, 39, 7, 1, false⟩, ⟨10185, 10441, 1024, 39, 7, 1, false⟩,
   ⟨10441, 10697, 1024, 38, 7, 1, false⟩, ⟨10697, 10953, 1024, 38, 6, 1, false⟩,
   ⟨10953, 11209, 1024, 38, 6, 1, false⟩, ⟨11209, 11465, 1024, 38, 6, 1, false⟩,
   ⟨11465, 11721, 1024, 37, 6, 1, false⟩, ⟨11721, 11977, 1024, 37, 6, 1, false⟩,
   ⟨11977, 12233, 1024, 37, 5, 1, false⟩, ⟨12233, 12489, 1024, 37, 5, 1, false⟩,
   ⟨12489, 12745, 1024, 36, 5, 1, false⟩, ⟨12745, 13001, 1024, 36, 5, 1, false⟩,
   ⟨13001, 13257, 1024, 36, 5, 1, false⟩, ⟨13257, 13769, 1024, 36, 8, 1, false⟩,
   ⟨13769, 14281, 1024, 35, 7, 1, false⟩, ⟨14281, 14793, 1024, 35, 6, 1, false⟩,
   ⟨14793, 15305, 1024, 34, 6, 1, false⟩, ⟨15305, 15817, 1024, 34, 5, 1, false⟩,
   ⟨15817, 16329, 1024, 33, 5, 1, false⟩, ⟨16329, 16841, 1024, 33, 5, 1, false⟩,
   ⟨16841, 17353, 1024, 32, 5, 1, false⟩, ⟨17353, 17865, 1024, 32, 5, 1, false⟩,
   ⟨17865, 18377, 1024, 31, 5, 1, false⟩, ⟨18377, 18889, 1024, 31, 5, 1, false⟩,
   ⟨18889, 19401, 1024, 30, 7, 0, false⟩, ⟨19401, 19913, 1024, 30, 6, 0, false⟩,
   ⟨19913, 20425, 1024, 29, 5, 0, false⟩, ⟨20425, 21449, 1024, 29, 6, 1, false⟩,
   ⟨21449, 22473, 1024, 28, 6, 1, false⟩, ⟨22473, 23497, 1024, 27, 5, 1, false⟩,
   ⟨23497, 24521, 1024, 26, 6, 0, false⟩, ⟨24521, 25545, 1024, 25, 5, 0, false⟩,
   ⟨25545, 26569, 1024, 24, 5, 0, false⟩, ⟨26569, 27593, 1024, 23, 5, 0, false⟩,
   ⟨27593, 28617, 1024, 22, 5, 0, false⟩, ⟨28617, 29641, 1024, 21, 4, 0, false⟩,
   ⟨29641, 30665, 1024, 20, 4, 0, false⟩, ⟨30665, 31689, 1024, 19, 4, 0, false⟩,
   ⟨31689, 32713, 1024, 18, 4, 0, false⟩, ⟨32713, 34761, 1024, 17, 6, 1, false⟩,
   ⟨34761, 36809, 1024, 15, 6, 0, false⟩, ⟨36809, 38857, 1024, 13, 5, 0, false⟩,
   ⟨38857, 40905, 1024, 11, 5, 0, false⟩, ⟨40905, 42953, 1024, 9, 5, 0, false⟩,
   ⟨42953, 45001, 1024, 7, 4, 0, false⟩, ⟨45001, 47049, 1024, 5, 4, 0, false⟩,
   ⟨47049, 49152, 1024, 3, 3, 0, false⟩]
theorem pcp101_od5_s1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp101_pPos pcp101_pNeg pcp101_pPosCol pcp101_pNegCol
      1024 1027 2640 2660 2000 5 48 1 49152 1024 7547 1024 pcp101_od5_s1_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp101_od5_s1_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od5_s1_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od5_s1_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od5_s1_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od5_s1_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od5_s1_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od5_s1_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od5_s1_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od5_s1_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od5_s1_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od5_s1_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od5_s1_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od5_s1_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od5_s1_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od5_s1_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od5_s1_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od5_s1_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od5_s1_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od5_s1_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od5_s1_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od5_s1_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od5_s1_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od5_s1_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od5_s1_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od5_s1_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od5_s1_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od5_s1_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od5_s1_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od5_s1_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od5_s1_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od5_s1_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od5_s1_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od5_s1_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od5_s1_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od5_s1_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od5_s1_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od5_s1_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od5_s1_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od5_s1_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od5_s1_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od5_s1_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od5_s1_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od5_s1_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od5_s1_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od5_s1_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od5_s1_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od5_s1_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od5_s1_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od5_s1_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od5_s1_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od5_s1_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od5_s1_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od5_s1_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od5_s1_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od5_s1_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od5_s1_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od5_s1_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od5_s1_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od5_s1_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od5_s1_59 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od5_s1_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od5_s1_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od5_s1_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od5_s1_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od5_s1_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od5_s1_65 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od5_s1_66 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od5_s1_67 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od5_s1_68 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od5_s1_69 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od5_s1_70 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od5_s1_71 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od5_s1_72 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od5_s1_73 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od5_s1_74 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od5_s1_75 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od5_s1_76 <|
  checkOddSegFast_nil (by decide)

theorem pcp101_od5_s1 :
    OnRect 1024 1027 2640 2660 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp101_alpha 48 1 5
        7547 1024 49152 1024) :=
  pcp101_oddSeg 5 7547 1024 (by decide) 49152 1024 (by decide)
    pcp101_od5_s1_boxes rfl pcp101_od5_s1_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
