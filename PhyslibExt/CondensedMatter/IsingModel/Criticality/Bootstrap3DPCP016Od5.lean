/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP016Core

/-!
# Parent Odd Continuum Chunk 5 for `[103/200,517/1000]x[7/5,701/500]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp016_od5_s0_0 :
    pcp016_odBoxOk 5
      ⟨96, 97, 16, 42, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp016_od5_s0_1 :
    pcp016_odBoxOk 5
      ⟨97, 98, 16, 42, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp016_od5_s0_2 :
    pcp016_odBoxOk 5
      ⟨196, 197, 32, 42, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp016_od5_s0_3 :
    pcp016_odBoxOk 5
      ⟨197, 198, 32, 42, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp016_od5_s0_4 :
    pcp016_odBoxOk 5
      ⟨198, 199, 32, 42, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp016_od5_s0_5 :
    pcp016_odBoxOk 5
      ⟨199, 200, 32, 42, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp016_od5_s0_6 :
    pcp016_odBoxOk 5
      ⟨200, 201, 32, 42, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp016_od5_s0_7 :
    pcp016_odBoxOk 5
      ⟨201, 202, 32, 42, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp016_od5_s0_8 :
    pcp016_odBoxOk 5
      ⟨202, 203, 32, 42, 15, 1, true⟩ = true := by
  decide +kernel
theorem pcp016_od5_s0_9 :
    pcp016_odBoxOk 5
      ⟨406, 407, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp016_od5_s0_10 :
    pcp016_odBoxOk 5
      ⟨407, 408, 64, 42, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp016_od5_s0_11 :
    pcp016_odBoxOk 5
      ⟨408, 409, 64, 42, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp016_od5_s0_12 :
    pcp016_odBoxOk 5
      ⟨409, 410, 64, 42, 14, 1, true⟩ = true := by
  decide +kernel
theorem pcp016_od5_s0_13 :
    pcp016_odBoxOk 5
      ⟨410, 411, 64, 42, 15, 1, true⟩ = true := by
  decide +kernel
theorem pcp016_od5_s0_14 :
    pcp016_odBoxOk 5
      ⟨822, 823, 128, 42, 14, 1, true⟩ = true := by
  decide +kernel
theorem pcp016_od5_s0_15 :
    pcp016_odBoxOk 5
      ⟨823, 824, 128, 42, 14, 1, true⟩ = true := by
  decide +kernel
theorem pcp016_od5_s0_16 :
    pcp016_odBoxOk 5
      ⟨824, 825, 128, 42, 15, 1, true⟩ = true := by
  decide +kernel
theorem pcp016_od5_s0_17 :
    pcp016_odBoxOk 5
      ⟨825, 826, 128, 42, 14, 4, true⟩ = true := by
  decide +kernel
theorem pcp016_od5_s0_18 :
    pcp016_odBoxOk 5
      ⟨826, 827, 128, 42, 19, 4, true⟩ = true := by
  decide +kernel
theorem pcp016_od5_s0_19 :
    pcp016_odBoxOk 5
      ⟨1654, 1655, 256, 48, 17, 4, true⟩ = true := by
  decide +kernel
theorem pcp016_od5_s0_20 :
    pcp016_odBoxOk 5
      ⟨6620, 6621, 1024, 48, 19, 5, true⟩ = true := by
  decide +kernel
def pcp016_od5_s0_boxes : List OddFastBox :=
  [⟨96, 97, 16, 42, 11, 1, true⟩, ⟨97, 98, 16, 42, 12, 1, true⟩, ⟨196, 197, 32, 42, 11, 1, true⟩,
   ⟨197, 198, 32, 42, 11, 1, true⟩, ⟨198, 199, 32, 42, 11, 1, true⟩,
   ⟨199, 200, 32, 42, 12, 1, true⟩, ⟨200, 201, 32, 42, 12, 1, true⟩,
   ⟨201, 202, 32, 42, 13, 1, true⟩, ⟨202, 203, 32, 42, 15, 1, true⟩,
   ⟨406, 407, 64, 42, 12, 1, true⟩, ⟨407, 408, 64, 42, 13, 1, true⟩,
   ⟨408, 409, 64, 42, 13, 1, true⟩, ⟨409, 410, 64, 42, 14, 1, true⟩,
   ⟨410, 411, 64, 42, 15, 1, true⟩, ⟨822, 823, 128, 42, 14, 1, true⟩,
   ⟨823, 824, 128, 42, 14, 1, true⟩, ⟨824, 825, 128, 42, 15, 1, true⟩,
   ⟨825, 826, 128, 42, 14, 4, true⟩, ⟨826, 827, 128, 42, 19, 4, true⟩,
   ⟨1654, 1655, 256, 48, 17, 4, true⟩, ⟨6620, 6621, 1024, 48, 19, 5, true⟩]
theorem pcp016_od5_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp016_pPos pcp016_pNeg pcp016_pPosCol pcp016_pNegCol
      515 517 1400 1402 1000 5 48 1 6621 1024 96 16 pcp016_od5_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp016_od5_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od5_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od5_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od5_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od5_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od5_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od5_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od5_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od5_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od5_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od5_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od5_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od5_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od5_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od5_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od5_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od5_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od5_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od5_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od5_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od5_s0_20 <|
  checkOddSegFast_nil (by decide)

theorem pcp016_od5_s0 :
    OnRect 515 517 1400 1402 1000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp016_alpha 48 1 5
        96 16 6621 1024) :=
  pcp016_oddSeg 5 96 16 (by decide) 6621 1024 (by decide)
    pcp016_od5_s0_boxes rfl pcp016_od5_s0_ok

theorem pcp016_od5_s1_0 :
    pcp016_odBoxOk 5
      ⟨6893, 6895, 1024, 48, 18, 2, false⟩ = true := by
  decide +kernel
theorem pcp016_od5_s1_1 :
    pcp016_odBoxOk 5
      ⟨6895, 6897, 1024, 48, 17, 2, false⟩ = true := by
  decide +kernel
theorem pcp016_od5_s1_2 :
    pcp016_odBoxOk 5
      ⟨6897, 6899, 1024, 48, 19, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od5_s1_3 :
    pcp016_odBoxOk 5
      ⟨6899, 6903, 1024, 48, 18, 2, false⟩ = true := by
  decide +kernel
theorem pcp016_od5_s1_4 :
    pcp016_odBoxOk 5
      ⟨6903, 6907, 1024, 48, 17, 2, false⟩ = true := by
  decide +kernel
theorem pcp016_od5_s1_5 :
    pcp016_odBoxOk 5
      ⟨6907, 6911, 1024, 48, 18, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od5_s1_6 :
    pcp016_odBoxOk 5
      ⟨6911, 6915, 1024, 48, 17, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od5_s1_7 :
    pcp016_odBoxOk 5
      ⟨6915, 6919, 1024, 48, 16, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od5_s1_8 :
    pcp016_odBoxOk 5
      ⟨6919, 6923, 1024, 48, 16, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od5_s1_9 :
    pcp016_odBoxOk 5
      ⟨6923, 6927, 1024, 48, 16, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od5_s1_10 :
    pcp016_odBoxOk 5
      ⟨6927, 6931, 1024, 48, 16, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od5_s1_11 :
    pcp016_odBoxOk 5
      ⟨6931, 6935, 1024, 48, 16, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od5_s1_12 :
    pcp016_odBoxOk 5
      ⟨6935, 6939, 1024, 48, 16, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od5_s1_13 :
    pcp016_odBoxOk 5
      ⟨6939, 6943, 1024, 48, 16, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od5_s1_14 :
    pcp016_odBoxOk 5
      ⟨6943, 6947, 1024, 48, 16, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od5_s1_15 :
    pcp016_odBoxOk 5
      ⟨6947, 6951, 1024, 48, 16, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od5_s1_16 :
    pcp016_odBoxOk 5
      ⟨6951, 6955, 1024, 48, 16, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od5_s1_17 :
    pcp016_odBoxOk 5
      ⟨6955, 6959, 1024, 48, 16, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od5_s1_18 :
    pcp016_odBoxOk 5
      ⟨6959, 6963, 1024, 48, 16, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od5_s1_19 :
    pcp016_odBoxOk 5
      ⟨6963, 6967, 1024, 48, 16, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od5_s1_20 :
    pcp016_odBoxOk 5
      ⟨6967, 6971, 1024, 48, 16, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od5_s1_21 :
    pcp016_odBoxOk 5
      ⟨6971, 6975, 1024, 48, 16, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od5_s1_22 :
    pcp016_odBoxOk 5
      ⟨6975, 6979, 1024, 48, 16, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od5_s1_23 :
    pcp016_odBoxOk 5
      ⟨6979, 6983, 1024, 48, 16, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od5_s1_24 :
    pcp016_odBoxOk 5
      ⟨6983, 6987, 1024, 48, 16, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od5_s1_25 :
    pcp016_odBoxOk 5
      ⟨6987, 6991, 1024, 48, 17, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od5_s1_26 :
    pcp016_odBoxOk 5
      ⟨6991, 6995, 1024, 48, 18, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od5_s1_27 :
    pcp016_odBoxOk 5
      ⟨6995, 6999, 1024, 48, 17, 2, false⟩ = true := by
  decide +kernel
theorem pcp016_od5_s1_28 :
    pcp016_odBoxOk 5
      ⟨6999, 7003, 1024, 48, 19, 2, false⟩ = true := by
  decide +kernel
theorem pcp016_od5_s1_29 :
    pcp016_odBoxOk 5
      ⟨7003, 7005, 1024, 48, 17, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od5_s1_30 :
    pcp016_odBoxOk 5
      ⟨7005, 7007, 1024, 48, 19, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od5_s1_31 :
    pcp016_odBoxOk 5
      ⟨7007, 7009, 1024, 48, 17, 2, false⟩ = true := by
  decide +kernel
theorem pcp016_od5_s1_32 :
    pcp016_odBoxOk 5
      ⟨7009, 7011, 1024, 48, 18, 2, false⟩ = true := by
  decide +kernel
theorem pcp016_od5_s1_33 :
    pcp016_odBoxOk 5
      ⟨7011, 7012, 1024, 48, 18, 2, false⟩ = true := by
  decide +kernel
theorem pcp016_od5_s1_34 :
    pcp016_odBoxOk 5
      ⟨7012, 7013, 1024, 48, 18, 2, false⟩ = true := by
  decide +kernel
def pcp016_od5_s1_boxes : List OddFastBox :=
  [⟨6893, 6895, 1024, 48, 18, 2, false⟩, ⟨6895, 6897, 1024, 48, 17, 2, false⟩,
   ⟨6897, 6899, 1024, 48, 19, 1, false⟩, ⟨6899, 6903, 1024, 48, 18, 2, false⟩,
   ⟨6903, 6907, 1024, 48, 17, 2, false⟩, ⟨6907, 6911, 1024, 48, 18, 1, false⟩,
   ⟨6911, 6915, 1024, 48, 17, 1, false⟩, ⟨6915, 6919, 1024, 48, 16, 1, false⟩,
   ⟨6919, 6923, 1024, 48, 16, 1, false⟩, ⟨6923, 6927, 1024, 48, 16, 1, false⟩,
   ⟨6927, 6931, 1024, 48, 16, 1, false⟩, ⟨6931, 6935, 1024, 48, 16, 1, false⟩,
   ⟨6935, 6939, 1024, 48, 16, 1, false⟩, ⟨6939, 6943, 1024, 48, 16, 1, false⟩,
   ⟨6943, 6947, 1024, 48, 16, 1, false⟩, ⟨6947, 6951, 1024, 48, 16, 1, false⟩,
   ⟨6951, 6955, 1024, 48, 16, 1, false⟩, ⟨6955, 6959, 1024, 48, 16, 1, false⟩,
   ⟨6959, 6963, 1024, 48, 16, 1, false⟩, ⟨6963, 6967, 1024, 48, 16, 1, false⟩,
   ⟨6967, 6971, 1024, 48, 16, 1, false⟩, ⟨6971, 6975, 1024, 48, 16, 1, false⟩,
   ⟨6975, 6979, 1024, 48, 16, 1, false⟩, ⟨6979, 6983, 1024, 48, 16, 1, false⟩,
   ⟨6983, 6987, 1024, 48, 16, 1, false⟩, ⟨6987, 6991, 1024, 48, 17, 1, false⟩,
   ⟨6991, 6995, 1024, 48, 18, 1, false⟩, ⟨6995, 6999, 1024, 48, 17, 2, false⟩,
   ⟨6999, 7003, 1024, 48, 19, 2, false⟩, ⟨7003, 7005, 1024, 48, 17, 1, false⟩,
   ⟨7005, 7007, 1024, 48, 19, 1, false⟩, ⟨7007, 7009, 1024, 48, 17, 2, false⟩,
   ⟨7009, 7011, 1024, 48, 18, 2, false⟩, ⟨7011, 7012, 1024, 48, 18, 2, false⟩,
   ⟨7012, 7013, 1024, 48, 18, 2, false⟩]
theorem pcp016_od5_s1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp016_pPos pcp016_pNeg pcp016_pPosCol pcp016_pNegCol
      515 517 1400 1402 1000 5 48 1 7013 1024 6893 1024 pcp016_od5_s1_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp016_od5_s1_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od5_s1_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od5_s1_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od5_s1_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od5_s1_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od5_s1_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od5_s1_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od5_s1_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od5_s1_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od5_s1_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od5_s1_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od5_s1_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od5_s1_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od5_s1_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od5_s1_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od5_s1_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od5_s1_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od5_s1_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od5_s1_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od5_s1_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od5_s1_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od5_s1_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od5_s1_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od5_s1_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od5_s1_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od5_s1_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od5_s1_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od5_s1_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od5_s1_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od5_s1_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od5_s1_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od5_s1_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od5_s1_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od5_s1_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od5_s1_34 <|
  checkOddSegFast_nil (by decide)

theorem pcp016_od5_s1 :
    OnRect 515 517 1400 1402 1000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp016_alpha 48 1 5
        6893 1024 7013 1024) :=
  pcp016_oddSeg 5 6893 1024 (by decide) 7013 1024 (by decide)
    pcp016_od5_s1_boxes rfl pcp016_od5_s1_ok

theorem pcp016_od5_s2_0 :
    pcp016_odBoxOk 5
      ⟨7253, 7255, 1024, 47, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od5_s2_1 :
    pcp016_odBoxOk 5
      ⟨7255, 7259, 1024, 47, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od5_s2_2 :
    pcp016_odBoxOk 5
      ⟨7259, 7267, 1024, 41, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od5_s2_3 :
    pcp016_odBoxOk 5
      ⟨7267, 7275, 1024, 41, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od5_s2_4 :
    pcp016_odBoxOk 5
      ⟨7275, 7283, 1024, 41, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od5_s2_5 :
    pcp016_odBoxOk 5
      ⟨7283, 7291, 1024, 41, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od5_s2_6 :
    pcp016_odBoxOk 5
      ⟨7291, 7299, 1024, 41, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od5_s2_7 :
    pcp016_odBoxOk 5
      ⟨7299, 7307, 1024, 41, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od5_s2_8 :
    pcp016_odBoxOk 5
      ⟨7307, 7315, 1024, 41, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od5_s2_9 :
    pcp016_odBoxOk 5
      ⟨7315, 7331, 1024, 41, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od5_s2_10 :
    pcp016_odBoxOk 5
      ⟨7331, 7347, 1024, 41, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od5_s2_11 :
    pcp016_odBoxOk 5
      ⟨7347, 7363, 1024, 41, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od5_s2_12 :
    pcp016_odBoxOk 5
      ⟨7363, 7379, 1024, 41, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od5_s2_13 :
    pcp016_odBoxOk 5
      ⟨7379, 7395, 1024, 41, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od5_s2_14 :
    pcp016_odBoxOk 5
      ⟨7395, 7411, 1024, 41, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od5_s2_15 :
    pcp016_odBoxOk 5
      ⟨7411, 7427, 1024, 41, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od5_s2_16 :
    pcp016_odBoxOk 5
      ⟨7427, 7443, 1024, 41, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od5_s2_17 :
    pcp016_odBoxOk 5
      ⟨7443, 7459, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od5_s2_18 :
    pcp016_odBoxOk 5
      ⟨7459, 7475, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od5_s2_19 :
    pcp016_odBoxOk 5
      ⟨7475, 7491, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od5_s2_20 :
    pcp016_odBoxOk 5
      ⟨7491, 7523, 1024, 41, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od5_s2_21 :
    pcp016_odBoxOk 5
      ⟨7523, 7555, 1024, 41, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od5_s2_22 :
    pcp016_odBoxOk 5
      ⟨7555, 7587, 1024, 41, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od5_s2_23 :
    pcp016_odBoxOk 5
      ⟨7587, 7619, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od5_s2_24 :
    pcp016_odBoxOk 5
      ⟨7619, 7651, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od5_s2_25 :
    pcp016_odBoxOk 5
      ⟨7651, 7683, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od5_s2_26 :
    pcp016_odBoxOk 5
      ⟨7683, 7715, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od5_s2_27 :
    pcp016_odBoxOk 5
      ⟨7715, 7747, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od5_s2_28 :
    pcp016_odBoxOk 5
      ⟨7747, 7779, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od5_s2_29 :
    pcp016_odBoxOk 5
      ⟨7779, 7811, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od5_s2_30 :
    pcp016_odBoxOk 5
      ⟨7811, 7843, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od5_s2_31 :
    pcp016_odBoxOk 5
      ⟨7843, 7875, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od5_s2_32 :
    pcp016_odBoxOk 5
      ⟨7875, 7939, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od5_s2_33 :
    pcp016_odBoxOk 5
      ⟨7939, 8003, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od5_s2_34 :
    pcp016_odBoxOk 5
      ⟨8003, 8067, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od5_s2_35 :
    pcp016_odBoxOk 5
      ⟨8067, 8131, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od5_s2_36 :
    pcp016_odBoxOk 5
      ⟨8131, 8195, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od5_s2_37 :
    pcp016_odBoxOk 5
      ⟨8195, 8259, 1024, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od5_s2_38 :
    pcp016_odBoxOk 5
      ⟨8259, 8323, 1024, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od5_s2_39 :
    pcp016_odBoxOk 5
      ⟨8323, 8387, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od5_s2_40 :
    pcp016_odBoxOk 5
      ⟨8387, 8451, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od5_s2_41 :
    pcp016_odBoxOk 5
      ⟨8451, 8515, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od5_s2_42 :
    pcp016_odBoxOk 5
      ⟨8515, 8579, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od5_s2_43 :
    pcp016_odBoxOk 5
      ⟨8579, 8643, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od5_s2_44 :
    pcp016_odBoxOk 5
      ⟨8643, 8707, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od5_s2_45 :
    pcp016_odBoxOk 5
      ⟨8707, 8835, 1024, 40, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od5_s2_46 :
    pcp016_odBoxOk 5
      ⟨8835, 8963, 1024, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od5_s2_47 :
    pcp016_odBoxOk 5
      ⟨8963, 9091, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od5_s2_48 :
    pcp016_odBoxOk 5
      ⟨9091, 9219, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od5_s2_49 :
    pcp016_odBoxOk 5
      ⟨9219, 9347, 1024, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od5_s2_50 :
    pcp016_odBoxOk 5
      ⟨9347, 9475, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od5_s2_51 :
    pcp016_odBoxOk 5
      ⟨9475, 9603, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od5_s2_52 :
    pcp016_odBoxOk 5
      ⟨9603, 9731, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od5_s2_53 :
    pcp016_odBoxOk 5
      ⟨9731, 9859, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od5_s2_54 :
    pcp016_odBoxOk 5
      ⟨9859, 9987, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od5_s2_55 :
    pcp016_odBoxOk 5
      ⟨9987, 10115, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od5_s2_56 :
    pcp016_odBoxOk 5
      ⟨10115, 10243, 1024, 39, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od5_s2_57 :
    pcp016_odBoxOk 5
      ⟨10243, 10371, 1024, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od5_s2_58 :
    pcp016_odBoxOk 5
      ⟨10371, 10499, 1024, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od5_s2_59 :
    pcp016_odBoxOk 5
      ⟨10499, 10627, 1024, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od5_s2_60 :
    pcp016_odBoxOk 5
      ⟨10627, 10755, 1024, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od5_s2_61 :
    pcp016_odBoxOk 5
      ⟨10755, 10883, 1024, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od5_s2_62 :
    pcp016_odBoxOk 5
      ⟨10883, 11139, 1024, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od5_s2_63 :
    pcp016_odBoxOk 5
      ⟨11139, 11395, 1024, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od5_s2_64 :
    pcp016_odBoxOk 5
      ⟨11395, 11651, 1024, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od5_s2_65 :
    pcp016_odBoxOk 5
      ⟨11651, 11907, 1024, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od5_s2_66 :
    pcp016_odBoxOk 5
      ⟨11907, 12163, 1024, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od5_s2_67 :
    pcp016_odBoxOk 5
      ⟨12163, 12419, 1024, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od5_s2_68 :
    pcp016_odBoxOk 5
      ⟨12419, 12675, 1024, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od5_s2_69 :
    pcp016_odBoxOk 5
      ⟨12675, 12931, 1024, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od5_s2_70 :
    pcp016_odBoxOk 5
      ⟨12931, 13187, 1024, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od5_s2_71 :
    pcp016_odBoxOk 5
      ⟨13187, 13443, 1024, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od5_s2_72 :
    pcp016_odBoxOk 5
      ⟨13443, 13699, 1024, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od5_s2_73 :
    pcp016_odBoxOk 5
      ⟨13699, 13955, 1024, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od5_s2_74 :
    pcp016_odBoxOk 5
      ⟨13955, 14211, 1024, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od5_s2_75 :
    pcp016_odBoxOk 5
      ⟨14211, 14467, 1024, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od5_s2_76 :
    pcp016_odBoxOk 5
      ⟨14467, 14723, 1024, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od5_s2_77 :
    pcp016_odBoxOk 5
      ⟨14723, 14979, 1024, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od5_s2_78 :
    pcp016_odBoxOk 5
      ⟨14979, 15235, 1024, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od5_s2_79 :
    pcp016_odBoxOk 5
      ⟨15235, 15491, 1024, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od5_s2_80 :
    pcp016_odBoxOk 5
      ⟨15491, 15747, 1024, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od5_s2_81 :
    pcp016_odBoxOk 5
      ⟨15747, 16259, 1024, 33, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od5_s2_82 :
    pcp016_odBoxOk 5
      ⟨16259, 16771, 1024, 33, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od5_s2_83 :
    pcp016_odBoxOk 5
      ⟨16771, 17283, 1024, 32, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od5_s2_84 :
    pcp016_odBoxOk 5
      ⟨17283, 17795, 1024, 32, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od5_s2_85 :
    pcp016_odBoxOk 5
      ⟨17795, 18307, 1024, 31, 8, 0, false⟩ = true := by
  decide +kernel
theorem pcp016_od5_s2_86 :
    pcp016_odBoxOk 5
      ⟨18307, 18819, 1024, 31, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp016_od5_s2_87 :
    pcp016_odBoxOk 5
      ⟨18819, 19331, 1024, 30, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp016_od5_s2_88 :
    pcp016_odBoxOk 5
      ⟨19331, 19843, 1024, 30, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp016_od5_s2_89 :
    pcp016_odBoxOk 5
      ⟨19843, 20355, 1024, 29, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp016_od5_s2_90 :
    pcp016_odBoxOk 5
      ⟨20355, 20867, 1024, 29, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp016_od5_s2_91 :
    pcp016_odBoxOk 5
      ⟨20867, 21379, 1024, 28, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp016_od5_s2_92 :
    pcp016_odBoxOk 5
      ⟨21379, 21891, 1024, 28, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp016_od5_s2_93 :
    pcp016_odBoxOk 5
      ⟨21891, 22403, 1024, 27, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp016_od5_s2_94 :
    pcp016_odBoxOk 5
      ⟨22403, 22915, 1024, 27, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp016_od5_s2_95 :
    pcp016_odBoxOk 5
      ⟨22915, 23939, 1024, 26, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od5_s2_96 :
    pcp016_odBoxOk 5
      ⟨23939, 24963, 1024, 25, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp016_od5_s2_97 :
    pcp016_odBoxOk 5
      ⟨24963, 25987, 1024, 24, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp016_od5_s2_98 :
    pcp016_odBoxOk 5
      ⟨25987, 27011, 1024, 23, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp016_od5_s2_99 :
    pcp016_odBoxOk 5
      ⟨27011, 28035, 1024, 22, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp016_od5_s2_100 :
    pcp016_odBoxOk 5
      ⟨28035, 29059, 1024, 21, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp016_od5_s2_101 :
    pcp016_odBoxOk 5
      ⟨29059, 30083, 1024, 20, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp016_od5_s2_102 :
    pcp016_odBoxOk 5
      ⟨30083, 31107, 1024, 19, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp016_od5_s2_103 :
    pcp016_odBoxOk 5
      ⟨31107, 32131, 1024, 18, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp016_od5_s2_104 :
    pcp016_odBoxOk 5
      ⟨32131, 33155, 1024, 17, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp016_od5_s2_105 :
    pcp016_odBoxOk 5
      ⟨33155, 34179, 1024, 16, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp016_od5_s2_106 :
    pcp016_odBoxOk 5
      ⟨34179, 35203, 1024, 15, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp016_od5_s2_107 :
    pcp016_odBoxOk 5
      ⟨35203, 36227, 1024, 14, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp016_od5_s2_108 :
    pcp016_odBoxOk 5
      ⟨36227, 37251, 1024, 13, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp016_od5_s2_109 :
    pcp016_odBoxOk 5
      ⟨37251, 39299, 1024, 12, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp016_od5_s2_110 :
    pcp016_odBoxOk 5
      ⟨39299, 41347, 1024, 10, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp016_od5_s2_111 :
    pcp016_odBoxOk 5
      ⟨41347, 43395, 1024, 8, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp016_od5_s2_112 :
    pcp016_odBoxOk 5
      ⟨43395, 45443, 1024, 6, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp016_od5_s2_113 :
    pcp016_odBoxOk 5
      ⟨90886, 94595, 2048, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp016_od5_s2_114 :
    pcp016_odBoxOk 5
      ⟨94595, 98304, 2048, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp016_od5_s2_boxes_c0 : List OddFastBox :=
  [⟨7253, 7255, 1024, 47, 14, 1, false⟩, ⟨7255, 7259, 1024, 47, 14, 1, false⟩,
   ⟨7259, 7267, 1024, 41, 15, 1, false⟩, ⟨7267, 7275, 1024, 41, 14, 1, false⟩,
   ⟨7275, 7283, 1024, 41, 14, 1, false⟩, ⟨7283, 7291, 1024, 41, 14, 1, false⟩,
   ⟨7291, 7299, 1024, 41, 13, 1, false⟩, ⟨7299, 7307, 1024, 41, 13, 1, false⟩,
   ⟨7307, 7315, 1024, 41, 13, 1, false⟩, ⟨7315, 7331, 1024, 41, 15, 1, false⟩,
   ⟨7331, 7347, 1024, 41, 14, 1, false⟩, ⟨7347, 7363, 1024, 41, 13, 1, false⟩,
   ⟨7363, 7379, 1024, 41, 13, 1, false⟩, ⟨7379, 7395, 1024, 41, 12, 1, false⟩,
   ⟨7395, 7411, 1024, 41, 12, 1, false⟩, ⟨7411, 7427, 1024, 41, 12, 1, false⟩,
   ⟨7427, 7443, 1024, 41, 12, 1, false⟩, ⟨7443, 7459, 1024, 41, 11, 1, false⟩,
   ⟨7459, 7475, 1024, 41, 11, 1, false⟩, ⟨7475, 7491, 1024, 41, 11, 1, false⟩,
   ⟨7491, 7523, 1024, 41, 13, 1, false⟩, ⟨7523, 7555, 1024, 41, 12, 1, false⟩,
   ⟨7555, 7587, 1024, 41, 12, 1, false⟩, ⟨7587, 7619, 1024, 41, 11, 1, false⟩,
   ⟨7619, 7651, 1024, 41, 11, 1, false⟩, ⟨7651, 7683, 1024, 41, 10, 1, false⟩,
   ⟨7683, 7715, 1024, 41, 10, 1, false⟩, ⟨7715, 7747, 1024, 41, 10, 1, false⟩,
   ⟨7747, 7779, 1024, 41, 10, 1, false⟩, ⟨7779, 7811, 1024, 41, 10, 1, false⟩,
   ⟨7811, 7843, 1024, 41, 9, 1, false⟩, ⟨7843, 7875, 1024, 41, 9, 1, false⟩,
   ⟨7875, 7939, 1024, 41, 11, 1, false⟩, ⟨7939, 8003, 1024, 41, 10, 1, false⟩,
   ⟨8003, 8067, 1024, 41, 10, 1, false⟩, ⟨8067, 8131, 1024, 41, 9, 1, false⟩,
   ⟨8131, 8195, 1024, 41, 9, 1, false⟩, ⟨8195, 8259, 1024, 40, 9, 1, false⟩,
   ⟨8259, 8323, 1024, 40, 9, 1, false⟩, ⟨8323, 8387, 1024, 40, 8, 1, false⟩,
   ⟨8387, 8451, 1024, 40, 8, 1, false⟩, ⟨8451, 8515, 1024, 40, 8, 1, false⟩,
   ⟨8515, 8579, 1024, 40, 8, 1, false⟩, ⟨8579, 8643, 1024, 40, 8, 1, false⟩,
   ⟨8643, 8707, 1024, 40, 7, 1, false⟩, ⟨8707, 8835, 1024, 40, 10, 1, false⟩,
   ⟨8835, 8963, 1024, 40, 9, 1, false⟩, ⟨8963, 9091, 1024, 40, 8, 1, false⟩,
   ⟨9091, 9219, 1024, 40, 8, 1, false⟩, ⟨9219, 9347, 1024, 39, 8, 1, false⟩,
   ⟨9347, 9475, 1024, 39, 7, 1, false⟩, ⟨9475, 9603, 1024, 39, 7, 1, false⟩,
   ⟨9603, 9731, 1024, 39, 7, 1, false⟩, ⟨9731, 9859, 1024, 39, 7, 1, false⟩,
   ⟨9859, 9987, 1024, 39, 7, 1, false⟩, ⟨9987, 10115, 1024, 39, 7, 1, false⟩,
   ⟨10115, 10243, 1024, 39, 6, 1, false⟩, ⟨10243, 10371, 1024, 38, 6, 1, false⟩,
   ⟨10371, 10499, 1024, 38, 6, 1, false⟩, ⟨10499, 10627, 1024, 38, 6, 1, false⟩]
def pcp016_od5_s2_boxes_c1 : List OddFastBox :=
  [⟨10627, 10755, 1024, 38, 6, 1, false⟩, ⟨10755, 10883, 1024, 38, 6, 1, false⟩,
   ⟨10883, 11139, 1024, 38, 9, 1, false⟩, ⟨11139, 11395, 1024, 38, 8, 1, false⟩,
   ⟨11395, 11651, 1024, 37, 7, 1, false⟩, ⟨11651, 11907, 1024, 37, 7, 1, false⟩,
   ⟨11907, 12163, 1024, 37, 7, 1, false⟩, ⟨12163, 12419, 1024, 37, 6, 1, false⟩,
   ⟨12419, 12675, 1024, 36, 6, 1, false⟩, ⟨12675, 12931, 1024, 36, 6, 1, false⟩,
   ⟨12931, 13187, 1024, 36, 6, 1, false⟩, ⟨13187, 13443, 1024, 36, 6, 1, false⟩,
   ⟨13443, 13699, 1024, 35, 6, 1, false⟩, ⟨13699, 13955, 1024, 35, 5, 1, false⟩,
   ⟨13955, 14211, 1024, 35, 5, 1, false⟩, ⟨14211, 14467, 1024, 35, 5, 1, false⟩,
   ⟨14467, 14723, 1024, 34, 5, 1, false⟩, ⟨14723, 14979, 1024, 34, 5, 1, false⟩,
   ⟨14979, 15235, 1024, 34, 5, 1, false⟩, ⟨15235, 15491, 1024, 34, 5, 1, false⟩,
   ⟨15491, 15747, 1024, 33, 5, 1, false⟩, ⟨15747, 16259, 1024, 33, 7, 1, false⟩,
   ⟨16259, 16771, 1024, 33, 6, 1, false⟩, ⟨16771, 17283, 1024, 32, 6, 1, false⟩,
   ⟨17283, 17795, 1024, 32, 6, 1, false⟩, ⟨17795, 18307, 1024, 31, 8, 0, false⟩,
   ⟨18307, 18819, 1024, 31, 6, 0, false⟩, ⟨18819, 19331, 1024, 30, 6, 0, false⟩,
   ⟨19331, 19843, 1024, 30, 5, 0, false⟩, ⟨19843, 20355, 1024, 29, 5, 0, false⟩,
   ⟨20355, 20867, 1024, 29, 5, 0, false⟩, ⟨20867, 21379, 1024, 28, 5, 0, false⟩,
   ⟨21379, 21891, 1024, 28, 5, 0, false⟩, ⟨21891, 22403, 1024, 27, 5, 0, false⟩,
   ⟨22403, 22915, 1024, 27, 4, 0, false⟩, ⟨22915, 23939, 1024, 26, 7, 1, false⟩,
   ⟨23939, 24963, 1024, 25, 7, 0, false⟩, ⟨24963, 25987, 1024, 24, 6, 0, false⟩,
   ⟨25987, 27011, 1024, 23, 5, 0, false⟩, ⟨27011, 28035, 1024, 22, 5, 0, false⟩,
   ⟨28035, 29059, 1024, 21, 5, 0, false⟩, ⟨29059, 30083, 1024, 20, 5, 0, false⟩,
   ⟨30083, 31107, 1024, 19, 5, 0, false⟩, ⟨31107, 32131, 1024, 18, 4, 0, false⟩,
   ⟨32131, 33155, 1024, 17, 4, 0, false⟩, ⟨33155, 34179, 1024, 16, 4, 0, false⟩,
   ⟨34179, 35203, 1024, 15, 4, 0, false⟩, ⟨35203, 36227, 1024, 14, 4, 0, false⟩,
   ⟨36227, 37251, 1024, 13, 4, 0, false⟩, ⟨37251, 39299, 1024, 12, 7, 0, false⟩,
   ⟨39299, 41347, 1024, 10, 6, 0, false⟩, ⟨41347, 43395, 1024, 8, 5, 0, false⟩,
   ⟨43395, 45443, 1024, 6, 5, 0, false⟩, ⟨90886, 94595, 2048, 4, 4, 0, false⟩,
   ⟨94595, 98304, 2048, 2, 2, 0, false⟩]
def pcp016_od5_s2_boxes : List OddFastBox :=
  pcp016_od5_s2_boxes_c0 ++ pcp016_od5_s2_boxes_c1
private theorem pcp016_od5_s2_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp016_pPos pcp016_pNeg pcp016_pPosCol pcp016_pNegCol
      515 517 1400 1402 1000 5 48 1 98304 2048
      10627 1024 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp016_pPos pcp016_pNeg pcp016_pPosCol pcp016_pNegCol
      515 517 1400 1402 1000 5 48 1 98304 2048
      7253 1024 (pcp016_od5_s2_boxes_c0 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp016_od5_s2_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od5_s2_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od5_s2_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od5_s2_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od5_s2_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od5_s2_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od5_s2_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od5_s2_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od5_s2_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od5_s2_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od5_s2_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od5_s2_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od5_s2_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od5_s2_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od5_s2_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od5_s2_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od5_s2_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od5_s2_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od5_s2_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od5_s2_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od5_s2_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od5_s2_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od5_s2_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od5_s2_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od5_s2_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od5_s2_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od5_s2_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od5_s2_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od5_s2_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od5_s2_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od5_s2_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od5_s2_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od5_s2_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od5_s2_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od5_s2_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od5_s2_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od5_s2_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od5_s2_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od5_s2_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od5_s2_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od5_s2_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od5_s2_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od5_s2_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od5_s2_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od5_s2_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od5_s2_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od5_s2_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od5_s2_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od5_s2_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od5_s2_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od5_s2_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od5_s2_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od5_s2_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od5_s2_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od5_s2_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od5_s2_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od5_s2_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od5_s2_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od5_s2_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od5_s2_59 <|
  hr
private theorem pcp016_od5_s2_ok_last :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp016_pPos pcp016_pNeg pcp016_pPosCol pcp016_pNegCol
      515 517 1400 1402 1000 5 48 1 98304 2048
      10627 1024 pcp016_od5_s2_boxes_c1 = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp016_od5_s2_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od5_s2_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od5_s2_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od5_s2_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od5_s2_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od5_s2_65 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od5_s2_66 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od5_s2_67 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od5_s2_68 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od5_s2_69 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od5_s2_70 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od5_s2_71 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od5_s2_72 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od5_s2_73 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od5_s2_74 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od5_s2_75 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od5_s2_76 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od5_s2_77 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od5_s2_78 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od5_s2_79 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od5_s2_80 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od5_s2_81 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od5_s2_82 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od5_s2_83 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od5_s2_84 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od5_s2_85 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od5_s2_86 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od5_s2_87 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od5_s2_88 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od5_s2_89 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od5_s2_90 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od5_s2_91 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od5_s2_92 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od5_s2_93 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od5_s2_94 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od5_s2_95 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od5_s2_96 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od5_s2_97 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od5_s2_98 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od5_s2_99 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od5_s2_100 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od5_s2_101 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od5_s2_102 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od5_s2_103 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od5_s2_104 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od5_s2_105 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od5_s2_106 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od5_s2_107 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od5_s2_108 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od5_s2_109 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od5_s2_110 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od5_s2_111 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od5_s2_112 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od5_s2_113 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od5_s2_114 <|
  checkOddSegFast_nil (by decide)
theorem pcp016_od5_s2_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp016_pPos pcp016_pNeg pcp016_pPosCol pcp016_pNegCol
      515 517 1400 1402 1000 5 48 1 98304 2048
      7253 1024 pcp016_od5_s2_boxes = true :=
  pcp016_od5_s2_ok_s0 <|
  pcp016_od5_s2_ok_last

theorem pcp016_od5_s2 :
    OnRect 515 517 1400 1402 1000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp016_alpha 48 1 5
        7253 1024 98304 2048) :=
  pcp016_oddSeg 5 7253 1024 (by decide) 98304 2048 (by decide)
    pcp016_od5_s2_boxes rfl pcp016_od5_s2_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
