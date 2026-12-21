/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP000Core

/-!
# Parent Odd Continuum Chunk 5 for `[103/200,517/1000]x[174/125,5577/4000]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp000_od5_s0_0 :
    pcp000_odBoxOk 5
      ⟨96, 97, 16, 42, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp000_od5_s0_1 :
    pcp000_odBoxOk 5
      ⟨97, 98, 16, 42, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp000_od5_s0_2 :
    pcp000_odBoxOk 5
      ⟨98, 99, 16, 42, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp000_od5_s0_3 :
    pcp000_odBoxOk 5
      ⟨99, 100, 16, 42, 14, 1, true⟩ = true := by
  decide +kernel
theorem pcp000_od5_s0_4 :
    pcp000_odBoxOk 5
      ⟨200, 201, 32, 42, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp000_od5_s0_5 :
    pcp000_odBoxOk 5
      ⟨201, 202, 32, 42, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp000_od5_s0_6 :
    pcp000_odBoxOk 5
      ⟨202, 203, 32, 42, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp000_od5_s0_7 :
    pcp000_odBoxOk 5
      ⟨203, 204, 32, 42, 14, 1, true⟩ = true := by
  decide +kernel
theorem pcp000_od5_s0_8 :
    pcp000_odBoxOk 5
      ⟨408, 409, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp000_od5_s0_9 :
    pcp000_odBoxOk 5
      ⟨409, 410, 64, 42, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp000_od5_s0_10 :
    pcp000_odBoxOk 5
      ⟨410, 411, 64, 42, 14, 1, true⟩ = true := by
  decide +kernel
theorem pcp000_od5_s0_11 :
    pcp000_odBoxOk 5
      ⟨411, 412, 64, 42, 14, 1, true⟩ = true := by
  decide +kernel
theorem pcp000_od5_s0_12 :
    pcp000_odBoxOk 5
      ⟨824, 825, 128, 42, 14, 1, true⟩ = true := by
  decide +kernel
theorem pcp000_od5_s0_13 :
    pcp000_odBoxOk 5
      ⟨825, 826, 128, 42, 15, 1, true⟩ = true := by
  decide +kernel
theorem pcp000_od5_s0_14 :
    pcp000_odBoxOk 5
      ⟨826, 827, 128, 42, 14, 4, true⟩ = true := by
  decide +kernel
theorem pcp000_od5_s0_15 :
    pcp000_odBoxOk 5
      ⟨1654, 1655, 256, 48, 14, 4, true⟩ = true := by
  decide +kernel
theorem pcp000_od5_s0_16 :
    pcp000_odBoxOk 5
      ⟨3310, 3311, 512, 48, 15, 4, true⟩ = true := by
  decide +kernel
theorem pcp000_od5_s0_17 :
    pcp000_odBoxOk 5
      ⟨6622, 6623, 1024, 48, 16, 4, true⟩ = true := by
  decide +kernel
def pcp000_od5_s0_boxes : List OddFastBox :=
  [⟨96, 97, 16, 42, 10, 1, true⟩, ⟨97, 98, 16, 42, 10, 1, true⟩, ⟨98, 99, 16, 42, 11, 1, true⟩,
   ⟨99, 100, 16, 42, 14, 1, true⟩, ⟨200, 201, 32, 42, 11, 1, true⟩,
   ⟨201, 202, 32, 42, 12, 1, true⟩, ⟨202, 203, 32, 42, 12, 1, true⟩,
   ⟨203, 204, 32, 42, 14, 1, true⟩, ⟨408, 409, 64, 42, 12, 1, true⟩,
   ⟨409, 410, 64, 42, 13, 1, true⟩, ⟨410, 411, 64, 42, 14, 1, true⟩,
   ⟨411, 412, 64, 42, 14, 1, true⟩, ⟨824, 825, 128, 42, 14, 1, true⟩,
   ⟨825, 826, 128, 42, 15, 1, true⟩, ⟨826, 827, 128, 42, 14, 4, true⟩,
   ⟨1654, 1655, 256, 48, 14, 4, true⟩, ⟨3310, 3311, 512, 48, 15, 4, true⟩,
   ⟨6622, 6623, 1024, 48, 16, 4, true⟩]
theorem pcp000_od5_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp000_pPos pcp000_pNeg pcp000_pPosCol pcp000_pNegCol
      2060 2068 5568 5577 4000 5 48 1 6623 1024 96 16 pcp000_od5_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp000_od5_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od5_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od5_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od5_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od5_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od5_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od5_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od5_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od5_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od5_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od5_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od5_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od5_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od5_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od5_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od5_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od5_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od5_s0_17 <|
  checkOddSegFast_nil (by decide)

theorem pcp000_od5_s0 :
    OnRect 2060 2068 5568 5577 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp000_alpha 48 1 5
        96 16 6623 1024) :=
  pcp000_oddSeg 5 96 16 (by decide) 6623 1024 (by decide)
    pcp000_od5_s0_boxes rfl pcp000_od5_s0_ok

theorem pcp000_od5_s1_0 :
    pcp000_odBoxOk 5
      ⟨6863, 6865, 1024, 48, 16, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od5_s1_1 :
    pcp000_odBoxOk 5
      ⟨6865, 6869, 1024, 48, 17, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od5_s1_2 :
    pcp000_odBoxOk 5
      ⟨6869, 6873, 1024, 48, 16, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od5_s1_3 :
    pcp000_odBoxOk 5
      ⟨6873, 6877, 1024, 48, 16, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od5_s1_4 :
    pcp000_odBoxOk 5
      ⟨6877, 6881, 1024, 48, 16, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od5_s1_5 :
    pcp000_odBoxOk 5
      ⟨6881, 6885, 1024, 48, 16, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od5_s1_6 :
    pcp000_odBoxOk 5
      ⟨6885, 6889, 1024, 48, 16, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od5_s1_7 :
    pcp000_odBoxOk 5
      ⟨6889, 6893, 1024, 48, 16, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od5_s1_8 :
    pcp000_odBoxOk 5
      ⟨6893, 6897, 1024, 48, 16, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od5_s1_9 :
    pcp000_odBoxOk 5
      ⟨6897, 6901, 1024, 48, 16, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od5_s1_10 :
    pcp000_odBoxOk 5
      ⟨6901, 6905, 1024, 48, 16, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od5_s1_11 :
    pcp000_odBoxOk 5
      ⟨6905, 6909, 1024, 48, 16, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od5_s1_12 :
    pcp000_odBoxOk 5
      ⟨6909, 6913, 1024, 48, 16, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od5_s1_13 :
    pcp000_odBoxOk 5
      ⟨6913, 6917, 1024, 48, 16, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od5_s1_14 :
    pcp000_odBoxOk 5
      ⟨6917, 6921, 1024, 48, 16, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od5_s1_15 :
    pcp000_odBoxOk 5
      ⟨6921, 6925, 1024, 48, 17, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od5_s1_16 :
    pcp000_odBoxOk 5
      ⟨6925, 6929, 1024, 48, 18, 2, false⟩ = true := by
  decide +kernel
theorem pcp000_od5_s1_17 :
    pcp000_odBoxOk 5
      ⟨6929, 6931, 1024, 48, 17, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od5_s1_18 :
    pcp000_odBoxOk 5
      ⟨6931, 6933, 1024, 48, 18, 2, false⟩ = true := by
  decide +kernel
theorem pcp000_od5_s1_19 :
    pcp000_odBoxOk 5
      ⟨6933, 6934, 1024, 48, 17, 2, false⟩ = true := by
  decide +kernel
theorem pcp000_od5_s1_20 :
    pcp000_odBoxOk 5
      ⟨6934, 6935, 1024, 48, 18, 2, false⟩ = true := by
  decide +kernel
def pcp000_od5_s1_boxes : List OddFastBox :=
  [⟨6863, 6865, 1024, 48, 16, 1, false⟩, ⟨6865, 6869, 1024, 48, 17, 1, false⟩,
   ⟨6869, 6873, 1024, 48, 16, 1, false⟩, ⟨6873, 6877, 1024, 48, 16, 1, false⟩,
   ⟨6877, 6881, 1024, 48, 16, 1, false⟩, ⟨6881, 6885, 1024, 48, 16, 1, false⟩,
   ⟨6885, 6889, 1024, 48, 16, 1, false⟩, ⟨6889, 6893, 1024, 48, 16, 1, false⟩,
   ⟨6893, 6897, 1024, 48, 16, 1, false⟩, ⟨6897, 6901, 1024, 48, 16, 1, false⟩,
   ⟨6901, 6905, 1024, 48, 16, 1, false⟩, ⟨6905, 6909, 1024, 48, 16, 1, false⟩,
   ⟨6909, 6913, 1024, 48, 16, 1, false⟩, ⟨6913, 6917, 1024, 48, 16, 1, false⟩,
   ⟨6917, 6921, 1024, 48, 16, 1, false⟩, ⟨6921, 6925, 1024, 48, 17, 1, false⟩,
   ⟨6925, 6929, 1024, 48, 18, 2, false⟩, ⟨6929, 6931, 1024, 48, 17, 1, false⟩,
   ⟨6931, 6933, 1024, 48, 18, 2, false⟩, ⟨6933, 6934, 1024, 48, 17, 2, false⟩,
   ⟨6934, 6935, 1024, 48, 18, 2, false⟩]
theorem pcp000_od5_s1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp000_pPos pcp000_pNeg pcp000_pPosCol pcp000_pNegCol
      2060 2068 5568 5577 4000 5 48 1 6935 1024 6863 1024 pcp000_od5_s1_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp000_od5_s1_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od5_s1_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od5_s1_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od5_s1_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od5_s1_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od5_s1_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od5_s1_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od5_s1_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od5_s1_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od5_s1_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od5_s1_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od5_s1_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od5_s1_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od5_s1_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od5_s1_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od5_s1_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od5_s1_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od5_s1_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od5_s1_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od5_s1_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od5_s1_20 <|
  checkOddSegFast_nil (by decide)

theorem pcp000_od5_s1 :
    OnRect 2060 2068 5568 5577 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp000_alpha 48 1 5
        6863 1024 6935 1024) :=
  pcp000_oddSeg 5 6863 1024 (by decide) 6935 1024 (by decide)
    pcp000_od5_s1_boxes rfl pcp000_od5_s1_ok

theorem pcp000_od5_s2_0 :
    pcp000_odBoxOk 5
      ⟨7207, 7209, 1024, 47, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od5_s2_1 :
    pcp000_odBoxOk 5
      ⟨7209, 7213, 1024, 47, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od5_s2_2 :
    pcp000_odBoxOk 5
      ⟨7213, 7221, 1024, 41, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od5_s2_3 :
    pcp000_odBoxOk 5
      ⟨7221, 7229, 1024, 41, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od5_s2_4 :
    pcp000_odBoxOk 5
      ⟨7229, 7237, 1024, 41, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od5_s2_5 :
    pcp000_odBoxOk 5
      ⟨7237, 7253, 1024, 41, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od5_s2_6 :
    pcp000_odBoxOk 5
      ⟨7253, 7269, 1024, 41, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od5_s2_7 :
    pcp000_odBoxOk 5
      ⟨7269, 7285, 1024, 41, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od5_s2_8 :
    pcp000_odBoxOk 5
      ⟨7285, 7301, 1024, 41, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od5_s2_9 :
    pcp000_odBoxOk 5
      ⟨7301, 7317, 1024, 41, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od5_s2_10 :
    pcp000_odBoxOk 5
      ⟨7317, 7333, 1024, 41, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od5_s2_11 :
    pcp000_odBoxOk 5
      ⟨7333, 7365, 1024, 41, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od5_s2_12 :
    pcp000_odBoxOk 5
      ⟨7365, 7397, 1024, 41, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od5_s2_13 :
    pcp000_odBoxOk 5
      ⟨7397, 7429, 1024, 41, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od5_s2_14 :
    pcp000_odBoxOk 5
      ⟨7429, 7461, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od5_s2_15 :
    pcp000_odBoxOk 5
      ⟨7461, 7493, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od5_s2_16 :
    pcp000_odBoxOk 5
      ⟨7493, 7525, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od5_s2_17 :
    pcp000_odBoxOk 5
      ⟨7525, 7557, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od5_s2_18 :
    pcp000_odBoxOk 5
      ⟨7557, 7621, 1024, 41, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od5_s2_19 :
    pcp000_odBoxOk 5
      ⟨7621, 7685, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od5_s2_20 :
    pcp000_odBoxOk 5
      ⟨7685, 7749, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od5_s2_21 :
    pcp000_odBoxOk 5
      ⟨7749, 7813, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od5_s2_22 :
    pcp000_odBoxOk 5
      ⟨7813, 7877, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od5_s2_23 :
    pcp000_odBoxOk 5
      ⟨7877, 7941, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od5_s2_24 :
    pcp000_odBoxOk 5
      ⟨7941, 8005, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od5_s2_25 :
    pcp000_odBoxOk 5
      ⟨8005, 8069, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od5_s2_26 :
    pcp000_odBoxOk 5
      ⟨8069, 8197, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od5_s2_27 :
    pcp000_odBoxOk 5
      ⟨8197, 8325, 1024, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od5_s2_28 :
    pcp000_odBoxOk 5
      ⟨8325, 8453, 1024, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od5_s2_29 :
    pcp000_odBoxOk 5
      ⟨8453, 8581, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od5_s2_30 :
    pcp000_odBoxOk 5
      ⟨8581, 8709, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od5_s2_31 :
    pcp000_odBoxOk 5
      ⟨8709, 8837, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od5_s2_32 :
    pcp000_odBoxOk 5
      ⟨8837, 8965, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od5_s2_33 :
    pcp000_odBoxOk 5
      ⟨8965, 9093, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od5_s2_34 :
    pcp000_odBoxOk 5
      ⟨9093, 9221, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od5_s2_35 :
    pcp000_odBoxOk 5
      ⟨9221, 9477, 1024, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od5_s2_36 :
    pcp000_odBoxOk 5
      ⟨9477, 9733, 1024, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od5_s2_37 :
    pcp000_odBoxOk 5
      ⟨9733, 9989, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od5_s2_38 :
    pcp000_odBoxOk 5
      ⟨9989, 10245, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od5_s2_39 :
    pcp000_odBoxOk 5
      ⟨10245, 10501, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od5_s2_40 :
    pcp000_odBoxOk 5
      ⟨10501, 10757, 1024, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od5_s2_41 :
    pcp000_odBoxOk 5
      ⟨10757, 11013, 1024, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od5_s2_42 :
    pcp000_odBoxOk 5
      ⟨11013, 11269, 1024, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od5_s2_43 :
    pcp000_odBoxOk 5
      ⟨11269, 11525, 1024, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od5_s2_44 :
    pcp000_odBoxOk 5
      ⟨11525, 11781, 1024, 37, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od5_s2_45 :
    pcp000_odBoxOk 5
      ⟨11781, 12293, 1024, 37, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od5_s2_46 :
    pcp000_odBoxOk 5
      ⟨12293, 12805, 1024, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od5_s2_47 :
    pcp000_odBoxOk 5
      ⟨12805, 13317, 1024, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od5_s2_48 :
    pcp000_odBoxOk 5
      ⟨13317, 13829, 1024, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od5_s2_49 :
    pcp000_odBoxOk 5
      ⟨13829, 14341, 1024, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od5_s2_50 :
    pcp000_odBoxOk 5
      ⟨14341, 14853, 1024, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od5_s2_51 :
    pcp000_odBoxOk 5
      ⟨14853, 15365, 1024, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od5_s2_52 :
    pcp000_odBoxOk 5
      ⟨15365, 15877, 1024, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od5_s2_53 :
    pcp000_odBoxOk 5
      ⟨15877, 16389, 1024, 33, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp000_od5_s2_54 :
    pcp000_odBoxOk 5
      ⟨16389, 16901, 1024, 32, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp000_od5_s2_55 :
    pcp000_odBoxOk 5
      ⟨16901, 17413, 1024, 32, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp000_od5_s2_56 :
    pcp000_odBoxOk 5
      ⟨17413, 17925, 1024, 31, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp000_od5_s2_57 :
    pcp000_odBoxOk 5
      ⟨17925, 18949, 1024, 31, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od5_s2_58 :
    pcp000_odBoxOk 5
      ⟨18949, 19973, 1024, 30, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od5_s2_59 :
    pcp000_odBoxOk 5
      ⟨19973, 20997, 1024, 29, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp000_od5_s2_60 :
    pcp000_odBoxOk 5
      ⟨20997, 22021, 1024, 28, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp000_od5_s2_61 :
    pcp000_odBoxOk 5
      ⟨22021, 23045, 1024, 27, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp000_od5_s2_62 :
    pcp000_odBoxOk 5
      ⟨23045, 24069, 1024, 26, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp000_od5_s2_63 :
    pcp000_odBoxOk 5
      ⟨24069, 25093, 1024, 25, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp000_od5_s2_64 :
    pcp000_odBoxOk 5
      ⟨25093, 26117, 1024, 24, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp000_od5_s2_65 :
    pcp000_odBoxOk 5
      ⟨26117, 27141, 1024, 23, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp000_od5_s2_66 :
    pcp000_odBoxOk 5
      ⟨27141, 28165, 1024, 22, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp000_od5_s2_67 :
    pcp000_odBoxOk 5
      ⟨28165, 29189, 1024, 21, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp000_od5_s2_68 :
    pcp000_odBoxOk 5
      ⟨29189, 31237, 1024, 20, 8, 0, false⟩ = true := by
  decide +kernel
theorem pcp000_od5_s2_69 :
    pcp000_odBoxOk 5
      ⟨31237, 33285, 1024, 18, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp000_od5_s2_70 :
    pcp000_odBoxOk 5
      ⟨33285, 35333, 1024, 16, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp000_od5_s2_71 :
    pcp000_odBoxOk 5
      ⟨35333, 37381, 1024, 14, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp000_od5_s2_72 :
    pcp000_odBoxOk 5
      ⟨37381, 39429, 1024, 12, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp000_od5_s2_73 :
    pcp000_odBoxOk 5
      ⟨39429, 41477, 1024, 10, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp000_od5_s2_74 :
    pcp000_odBoxOk 5
      ⟨41477, 43525, 1024, 8, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp000_od5_s2_75 :
    pcp000_odBoxOk 5
      ⟨43525, 45573, 1024, 6, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp000_od5_s2_76 :
    pcp000_odBoxOk 5
      ⟨45573, 49152, 1024, 4, 4, 0, false⟩ = true := by
  decide +kernel
def pcp000_od5_s2_boxes : List OddFastBox :=
  [⟨7207, 7209, 1024, 47, 15, 1, false⟩, ⟨7209, 7213, 1024, 47, 14, 1, false⟩,
   ⟨7213, 7221, 1024, 41, 14, 1, false⟩, ⟨7221, 7229, 1024, 41, 14, 1, false⟩,
   ⟨7229, 7237, 1024, 41, 13, 1, false⟩, ⟨7237, 7253, 1024, 41, 14, 1, false⟩,
   ⟨7253, 7269, 1024, 41, 13, 1, false⟩, ⟨7269, 7285, 1024, 41, 12, 1, false⟩,
   ⟨7285, 7301, 1024, 41, 12, 1, false⟩, ⟨7301, 7317, 1024, 41, 12, 1, false⟩,
   ⟨7317, 7333, 1024, 41, 12, 1, false⟩, ⟨7333, 7365, 1024, 41, 13, 1, false⟩,
   ⟨7365, 7397, 1024, 41, 12, 1, false⟩, ⟨7397, 7429, 1024, 41, 12, 1, false⟩,
   ⟨7429, 7461, 1024, 41, 11, 1, false⟩, ⟨7461, 7493, 1024, 41, 10, 1, false⟩,
   ⟨7493, 7525, 1024, 41, 10, 1, false⟩, ⟨7525, 7557, 1024, 41, 10, 1, false⟩,
   ⟨7557, 7621, 1024, 41, 13, 1, false⟩, ⟨7621, 7685, 1024, 41, 11, 1, false⟩,
   ⟨7685, 7749, 1024, 41, 10, 1, false⟩, ⟨7749, 7813, 1024, 41, 10, 1, false⟩,
   ⟨7813, 7877, 1024, 41, 9, 1, false⟩, ⟨7877, 7941, 1024, 41, 9, 1, false⟩,
   ⟨7941, 8005, 1024, 41, 9, 1, false⟩, ⟨8005, 8069, 1024, 41, 8, 1, false⟩,
   ⟨8069, 8197, 1024, 41, 10, 1, false⟩, ⟨8197, 8325, 1024, 40, 9, 1, false⟩,
   ⟨8325, 8453, 1024, 40, 9, 1, false⟩, ⟨8453, 8581, 1024, 40, 8, 1, false⟩,
   ⟨8581, 8709, 1024, 40, 8, 1, false⟩, ⟨8709, 8837, 1024, 40, 7, 1, false⟩,
   ⟨8837, 8965, 1024, 40, 7, 1, false⟩, ⟨8965, 9093, 1024, 40, 7, 1, false⟩,
   ⟨9093, 9221, 1024, 40, 7, 1, false⟩, ⟨9221, 9477, 1024, 39, 9, 1, false⟩,
   ⟨9477, 9733, 1024, 39, 8, 1, false⟩, ⟨9733, 9989, 1024, 39, 7, 1, false⟩,
   ⟨9989, 10245, 1024, 39, 7, 1, false⟩, ⟨10245, 10501, 1024, 38, 7, 1, false⟩,
   ⟨10501, 10757, 1024, 38, 6, 1, false⟩, ⟨10757, 11013, 1024, 38, 6, 1, false⟩,
   ⟨11013, 11269, 1024, 38, 6, 1, false⟩, ⟨11269, 11525, 1024, 37, 6, 1, false⟩,
   ⟨11525, 11781, 1024, 37, 5, 1, false⟩, ⟨11781, 12293, 1024, 37, 8, 1, false⟩,
   ⟨12293, 12805, 1024, 36, 7, 1, false⟩, ⟨12805, 13317, 1024, 36, 7, 1, false⟩,
   ⟨13317, 13829, 1024, 35, 6, 1, false⟩, ⟨13829, 14341, 1024, 35, 6, 1, false⟩,
   ⟨14341, 14853, 1024, 34, 5, 1, false⟩, ⟨14853, 15365, 1024, 34, 5, 1, false⟩,
   ⟨15365, 15877, 1024, 33, 5, 1, false⟩, ⟨15877, 16389, 1024, 33, 7, 0, false⟩,
   ⟨16389, 16901, 1024, 32, 6, 0, false⟩, ⟨16901, 17413, 1024, 32, 5, 0, false⟩,
   ⟨17413, 17925, 1024, 31, 5, 0, false⟩, ⟨17925, 18949, 1024, 31, 7, 1, false⟩,
   ⟨18949, 19973, 1024, 30, 6, 1, false⟩, ⟨19973, 20997, 1024, 29, 6, 0, false⟩,
   ⟨20997, 22021, 1024, 28, 6, 0, false⟩, ⟨22021, 23045, 1024, 27, 5, 0, false⟩,
   ⟨23045, 24069, 1024, 26, 5, 0, false⟩, ⟨24069, 25093, 1024, 25, 5, 0, false⟩,
   ⟨25093, 26117, 1024, 24, 5, 0, false⟩, ⟨26117, 27141, 1024, 23, 5, 0, false⟩,
   ⟨27141, 28165, 1024, 22, 5, 0, false⟩, ⟨28165, 29189, 1024, 21, 4, 0, false⟩,
   ⟨29189, 31237, 1024, 20, 8, 0, false⟩, ⟨31237, 33285, 1024, 18, 6, 0, false⟩,
   ⟨33285, 35333, 1024, 16, 6, 0, false⟩, ⟨35333, 37381, 1024, 14, 5, 0, false⟩,
   ⟨37381, 39429, 1024, 12, 5, 0, false⟩, ⟨39429, 41477, 1024, 10, 5, 0, false⟩,
   ⟨41477, 43525, 1024, 8, 5, 0, false⟩, ⟨43525, 45573, 1024, 6, 4, 0, false⟩,
   ⟨45573, 49152, 1024, 4, 4, 0, false⟩]
theorem pcp000_od5_s2_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp000_pPos pcp000_pNeg pcp000_pPosCol pcp000_pNegCol
      2060 2068 5568 5577 4000 5 48 1 49152 1024 7207 1024 pcp000_od5_s2_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp000_od5_s2_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od5_s2_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od5_s2_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od5_s2_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od5_s2_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od5_s2_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od5_s2_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od5_s2_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od5_s2_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od5_s2_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od5_s2_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od5_s2_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od5_s2_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od5_s2_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od5_s2_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od5_s2_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od5_s2_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od5_s2_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od5_s2_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od5_s2_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od5_s2_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od5_s2_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od5_s2_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od5_s2_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od5_s2_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od5_s2_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od5_s2_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od5_s2_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od5_s2_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od5_s2_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od5_s2_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od5_s2_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od5_s2_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od5_s2_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od5_s2_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od5_s2_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od5_s2_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od5_s2_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od5_s2_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od5_s2_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od5_s2_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od5_s2_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od5_s2_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od5_s2_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od5_s2_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od5_s2_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od5_s2_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od5_s2_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od5_s2_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od5_s2_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od5_s2_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od5_s2_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od5_s2_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od5_s2_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od5_s2_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od5_s2_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od5_s2_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od5_s2_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od5_s2_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od5_s2_59 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od5_s2_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od5_s2_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od5_s2_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od5_s2_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od5_s2_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od5_s2_65 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od5_s2_66 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od5_s2_67 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od5_s2_68 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od5_s2_69 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od5_s2_70 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od5_s2_71 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od5_s2_72 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od5_s2_73 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od5_s2_74 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od5_s2_75 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od5_s2_76 <|
  checkOddSegFast_nil (by decide)

theorem pcp000_od5_s2 :
    OnRect 2060 2068 5568 5577 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp000_alpha 48 1 5
        7207 1024 49152 1024) :=
  pcp000_oddSeg 5 7207 1024 (by decide) 49152 1024 (by decide)
    pcp000_od5_s2_boxes rfl pcp000_od5_s2_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
