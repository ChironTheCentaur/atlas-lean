/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP045Core

/-!
# Parent Odd Continuum Chunk 5 for `[103/200,517/1000]x[1383/1000,693/500]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp045_od5_s0_0 :
    pcp045_odBoxOk 5
      ⟨96, 97, 16, 42, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp045_od5_s0_1 :
    pcp045_odBoxOk 5
      ⟨97, 98, 16, 42, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp045_od5_s0_2 :
    pcp045_odBoxOk 5
      ⟨98, 99, 16, 42, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp045_od5_s0_3 :
    pcp045_odBoxOk 5
      ⟨198, 199, 32, 42, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp045_od5_s0_4 :
    pcp045_odBoxOk 5
      ⟨199, 200, 32, 42, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp045_od5_s0_5 :
    pcp045_odBoxOk 5
      ⟨200, 201, 32, 42, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp045_od5_s0_6 :
    pcp045_odBoxOk 5
      ⟨201, 202, 32, 42, 14, 4, true⟩ = true := by
  decide +kernel
theorem pcp045_od5_s0_7 :
    pcp045_odBoxOk 5
      ⟨404, 405, 64, 42, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp045_od5_s0_8 :
    pcp045_odBoxOk 5
      ⟨405, 406, 64, 42, 14, 1, true⟩ = true := by
  decide +kernel
theorem pcp045_od5_s0_9 :
    pcp045_odBoxOk 5
      ⟨406, 407, 64, 42, 14, 4, true⟩ = true := by
  decide +kernel
theorem pcp045_od5_s0_10 :
    pcp045_odBoxOk 5
      ⟨814, 815, 128, 42, 16, 1, true⟩ = true := by
  decide +kernel
theorem pcp045_od5_s0_11 :
    pcp045_odBoxOk 5
      ⟨815, 816, 128, 42, 15, 4, true⟩ = true := by
  decide +kernel
theorem pcp045_od5_s0_12 :
    pcp045_odBoxOk 5
      ⟨3264, 3265, 512, 48, 15, 4, true⟩ = true := by
  decide +kernel
theorem pcp045_od5_s0_13 :
    pcp045_odBoxOk 5
      ⟨6530, 6531, 1024, 48, 16, 4, true⟩ = true := by
  decide +kernel
def pcp045_od5_s0_boxes : List OddFastBox :=
  [⟨96, 97, 16, 42, 10, 1, true⟩, ⟨97, 98, 16, 42, 11, 1, true⟩, ⟨98, 99, 16, 42, 13, 1, true⟩,
   ⟨198, 199, 32, 42, 11, 1, true⟩, ⟨199, 200, 32, 42, 12, 1, true⟩,
   ⟨200, 201, 32, 42, 12, 1, true⟩, ⟨201, 202, 32, 42, 14, 4, true⟩,
   ⟨404, 405, 64, 42, 13, 1, true⟩, ⟨405, 406, 64, 42, 14, 1, true⟩,
   ⟨406, 407, 64, 42, 14, 4, true⟩, ⟨814, 815, 128, 42, 16, 1, true⟩,
   ⟨815, 816, 128, 42, 15, 4, true⟩, ⟨3264, 3265, 512, 48, 15, 4, true⟩,
   ⟨6530, 6531, 1024, 48, 16, 4, true⟩]
theorem pcp045_od5_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp045_pPos pcp045_pNeg pcp045_pPosCol pcp045_pNegCol
      515 517 1383 1386 1000 5 48 1 6531 1024 96 16 pcp045_od5_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp045_od5_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od5_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od5_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od5_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od5_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od5_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od5_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od5_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od5_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od5_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od5_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od5_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od5_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od5_s0_13 <|
  checkOddSegFast_nil (by decide)

theorem pcp045_od5_s0 :
    OnRect 515 517 1383 1386 1000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp045_alpha 48 1 5
        96 16 6531 1024) :=
  pcp045_oddSeg 5 96 16 (by decide) 6531 1024 (by decide)
    pcp045_od5_s0_boxes rfl pcp045_od5_s0_ok

theorem pcp045_od5_s1_0 :
    pcp045_odBoxOk 5
      ⟨6691, 6693, 1024, 48, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od5_s1_1 :
    pcp045_odBoxOk 5
      ⟨6693, 6697, 1024, 48, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od5_s1_2 :
    pcp045_odBoxOk 5
      ⟨6697, 6705, 1024, 42, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od5_s1_3 :
    pcp045_odBoxOk 5
      ⟨6705, 6713, 1024, 42, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od5_s1_4 :
    pcp045_odBoxOk 5
      ⟨6713, 6721, 1024, 42, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od5_s1_5 :
    pcp045_odBoxOk 5
      ⟨6721, 6729, 1024, 42, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od5_s1_6 :
    pcp045_odBoxOk 5
      ⟨6729, 6737, 1024, 42, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od5_s1_7 :
    pcp045_odBoxOk 5
      ⟨6737, 6745, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od5_s1_8 :
    pcp045_odBoxOk 5
      ⟨6745, 6753, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od5_s1_9 :
    pcp045_odBoxOk 5
      ⟨6753, 6761, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od5_s1_10 :
    pcp045_odBoxOk 5
      ⟨6761, 6777, 1024, 42, 16, 2, false⟩ = true := by
  decide +kernel
theorem pcp045_od5_s1_11 :
    pcp045_odBoxOk 5
      ⟨6777, 6793, 1024, 42, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od5_s1_12 :
    pcp045_odBoxOk 5
      ⟨6793, 6809, 1024, 42, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od5_s1_13 :
    pcp045_odBoxOk 5
      ⟨6809, 6825, 1024, 42, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od5_s1_14 :
    pcp045_odBoxOk 5
      ⟨6825, 6841, 1024, 42, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od5_s1_15 :
    pcp045_odBoxOk 5
      ⟨6841, 6857, 1024, 42, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od5_s1_16 :
    pcp045_odBoxOk 5
      ⟨6857, 6873, 1024, 42, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od5_s1_17 :
    pcp045_odBoxOk 5
      ⟨6873, 6889, 1024, 42, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od5_s1_18 :
    pcp045_odBoxOk 5
      ⟨6889, 6905, 1024, 42, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od5_s1_19 :
    pcp045_odBoxOk 5
      ⟨6905, 6913, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od5_s1_20 :
    pcp045_odBoxOk 5
      ⟨6913, 6921, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od5_s1_21 :
    pcp045_odBoxOk 5
      ⟨6921, 6929, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od5_s1_22 :
    pcp045_odBoxOk 5
      ⟨6929, 6937, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od5_s1_23 :
    pcp045_odBoxOk 5
      ⟨6937, 6945, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od5_s1_24 :
    pcp045_odBoxOk 5
      ⟨6945, 6953, 1024, 42, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od5_s1_25 :
    pcp045_odBoxOk 5
      ⟨6953, 6961, 1024, 42, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od5_s1_26 :
    pcp045_odBoxOk 5
      ⟨6961, 6969, 1024, 42, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od5_s1_27 :
    pcp045_odBoxOk 5
      ⟨6969, 6977, 1024, 42, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od5_s1_28 :
    pcp045_odBoxOk 5
      ⟨6977, 6981, 1024, 48, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od5_s1_29 :
    pcp045_odBoxOk 5
      ⟨6981, 6985, 1024, 48, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od5_s1_30 :
    pcp045_odBoxOk 5
      ⟨6985, 6989, 1024, 48, 17, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od5_s1_31 :
    pcp045_odBoxOk 5
      ⟨6989, 6991, 1024, 48, 18, 2, false⟩ = true := by
  decide +kernel
def pcp045_od5_s1_boxes : List OddFastBox :=
  [⟨6691, 6693, 1024, 48, 14, 1, false⟩, ⟨6693, 6697, 1024, 48, 14, 1, false⟩,
   ⟨6697, 6705, 1024, 42, 15, 1, false⟩, ⟨6705, 6713, 1024, 42, 14, 1, false⟩,
   ⟨6713, 6721, 1024, 42, 14, 1, false⟩, ⟨6721, 6729, 1024, 42, 14, 1, false⟩,
   ⟨6729, 6737, 1024, 42, 14, 1, false⟩, ⟨6737, 6745, 1024, 42, 13, 1, false⟩,
   ⟨6745, 6753, 1024, 42, 13, 1, false⟩, ⟨6753, 6761, 1024, 42, 13, 1, false⟩,
   ⟨6761, 6777, 1024, 42, 16, 2, false⟩, ⟨6777, 6793, 1024, 42, 15, 1, false⟩,
   ⟨6793, 6809, 1024, 42, 14, 1, false⟩, ⟨6809, 6825, 1024, 42, 14, 1, false⟩,
   ⟨6825, 6841, 1024, 42, 14, 1, false⟩, ⟨6841, 6857, 1024, 42, 14, 1, false⟩,
   ⟨6857, 6873, 1024, 42, 14, 1, false⟩, ⟨6873, 6889, 1024, 42, 14, 1, false⟩,
   ⟨6889, 6905, 1024, 42, 15, 1, false⟩, ⟨6905, 6913, 1024, 42, 13, 1, false⟩,
   ⟨6913, 6921, 1024, 42, 13, 1, false⟩, ⟨6921, 6929, 1024, 42, 13, 1, false⟩,
   ⟨6929, 6937, 1024, 42, 13, 1, false⟩, ⟨6937, 6945, 1024, 42, 13, 1, false⟩,
   ⟨6945, 6953, 1024, 42, 14, 1, false⟩, ⟨6953, 6961, 1024, 42, 14, 1, false⟩,
   ⟨6961, 6969, 1024, 42, 14, 1, false⟩, ⟨6969, 6977, 1024, 42, 15, 1, false⟩,
   ⟨6977, 6981, 1024, 48, 14, 1, false⟩, ⟨6981, 6985, 1024, 48, 15, 1, false⟩,
   ⟨6985, 6989, 1024, 48, 17, 1, false⟩, ⟨6989, 6991, 1024, 48, 18, 2, false⟩]
theorem pcp045_od5_s1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp045_pPos pcp045_pNeg pcp045_pPosCol pcp045_pNegCol
      515 517 1383 1386 1000 5 48 1 6991 1024 6691 1024 pcp045_od5_s1_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp045_od5_s1_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od5_s1_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od5_s1_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od5_s1_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od5_s1_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od5_s1_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od5_s1_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od5_s1_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od5_s1_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od5_s1_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od5_s1_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od5_s1_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od5_s1_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od5_s1_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od5_s1_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od5_s1_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od5_s1_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od5_s1_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od5_s1_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od5_s1_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od5_s1_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od5_s1_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od5_s1_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od5_s1_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od5_s1_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od5_s1_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od5_s1_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od5_s1_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od5_s1_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od5_s1_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od5_s1_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od5_s1_31 <|
  checkOddSegFast_nil (by decide)

theorem pcp045_od5_s1 :
    OnRect 515 517 1383 1386 1000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp045_alpha 48 1 5
        6691 1024 6991 1024) :=
  pcp045_oddSeg 5 6691 1024 (by decide) 6991 1024 (by decide)
    pcp045_od5_s1_boxes rfl pcp045_od5_s1_ok

theorem pcp045_od5_s2_0 :
    pcp045_odBoxOk 5
      ⟨7199, 7203, 1024, 47, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od5_s2_1 :
    pcp045_odBoxOk 5
      ⟨7203, 7211, 1024, 41, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od5_s2_2 :
    pcp045_odBoxOk 5
      ⟨7211, 7227, 1024, 41, 16, 2, false⟩ = true := by
  decide +kernel
theorem pcp045_od5_s2_3 :
    pcp045_odBoxOk 5
      ⟨7227, 7243, 1024, 41, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od5_s2_4 :
    pcp045_odBoxOk 5
      ⟨7243, 7259, 1024, 41, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od5_s2_5 :
    pcp045_odBoxOk 5
      ⟨7259, 7275, 1024, 41, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od5_s2_6 :
    pcp045_odBoxOk 5
      ⟨7275, 7291, 1024, 41, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od5_s2_7 :
    pcp045_odBoxOk 5
      ⟨7291, 7307, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od5_s2_8 :
    pcp045_odBoxOk 5
      ⟨7307, 7339, 1024, 41, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od5_s2_9 :
    pcp045_odBoxOk 5
      ⟨7339, 7371, 1024, 41, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od5_s2_10 :
    pcp045_odBoxOk 5
      ⟨7371, 7403, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od5_s2_11 :
    pcp045_odBoxOk 5
      ⟨7403, 7435, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od5_s2_12 :
    pcp045_odBoxOk 5
      ⟨7435, 7467, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od5_s2_13 :
    pcp045_odBoxOk 5
      ⟨7467, 7499, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od5_s2_14 :
    pcp045_odBoxOk 5
      ⟨7499, 7531, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od5_s2_15 :
    pcp045_odBoxOk 5
      ⟨7531, 7563, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od5_s2_16 :
    pcp045_odBoxOk 5
      ⟨7563, 7627, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od5_s2_17 :
    pcp045_odBoxOk 5
      ⟨7627, 7691, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od5_s2_18 :
    pcp045_odBoxOk 5
      ⟨7691, 7755, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od5_s2_19 :
    pcp045_odBoxOk 5
      ⟨7755, 7819, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od5_s2_20 :
    pcp045_odBoxOk 5
      ⟨7819, 7883, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od5_s2_21 :
    pcp045_odBoxOk 5
      ⟨7883, 7947, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od5_s2_22 :
    pcp045_odBoxOk 5
      ⟨7947, 8011, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od5_s2_23 :
    pcp045_odBoxOk 5
      ⟨8011, 8075, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od5_s2_24 :
    pcp045_odBoxOk 5
      ⟨8075, 8203, 1024, 41, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od5_s2_25 :
    pcp045_odBoxOk 5
      ⟨8203, 8331, 1024, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od5_s2_26 :
    pcp045_odBoxOk 5
      ⟨8331, 8459, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od5_s2_27 :
    pcp045_odBoxOk 5
      ⟨8459, 8587, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od5_s2_28 :
    pcp045_odBoxOk 5
      ⟨8587, 8715, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od5_s2_29 :
    pcp045_odBoxOk 5
      ⟨8715, 8843, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od5_s2_30 :
    pcp045_odBoxOk 5
      ⟨8843, 8971, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od5_s2_31 :
    pcp045_odBoxOk 5
      ⟨8971, 9099, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od5_s2_32 :
    pcp045_odBoxOk 5
      ⟨9099, 9227, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od5_s2_33 :
    pcp045_odBoxOk 5
      ⟨9227, 9355, 1024, 39, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od5_s2_34 :
    pcp045_odBoxOk 5
      ⟨9355, 9483, 1024, 39, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od5_s2_35 :
    pcp045_odBoxOk 5
      ⟨9483, 9739, 1024, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od5_s2_36 :
    pcp045_odBoxOk 5
      ⟨9739, 9995, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od5_s2_37 :
    pcp045_odBoxOk 5
      ⟨9995, 10251, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od5_s2_38 :
    pcp045_odBoxOk 5
      ⟨10251, 10507, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od5_s2_39 :
    pcp045_odBoxOk 5
      ⟨10507, 10763, 1024, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od5_s2_40 :
    pcp045_odBoxOk 5
      ⟨10763, 11019, 1024, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od5_s2_41 :
    pcp045_odBoxOk 5
      ⟨11019, 11275, 1024, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od5_s2_42 :
    pcp045_odBoxOk 5
      ⟨11275, 11531, 1024, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od5_s2_43 :
    pcp045_odBoxOk 5
      ⟨11531, 11787, 1024, 37, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od5_s2_44 :
    pcp045_odBoxOk 5
      ⟨11787, 12043, 1024, 37, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od5_s2_45 :
    pcp045_odBoxOk 5
      ⟨12043, 12299, 1024, 37, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od5_s2_46 :
    pcp045_odBoxOk 5
      ⟨12299, 12555, 1024, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od5_s2_47 :
    pcp045_odBoxOk 5
      ⟨12555, 12811, 1024, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od5_s2_48 :
    pcp045_odBoxOk 5
      ⟨12811, 13067, 1024, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od5_s2_49 :
    pcp045_odBoxOk 5
      ⟨13067, 13323, 1024, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od5_s2_50 :
    pcp045_odBoxOk 5
      ⟨13323, 13579, 1024, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od5_s2_51 :
    pcp045_odBoxOk 5
      ⟨13579, 13835, 1024, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od5_s2_52 :
    pcp045_odBoxOk 5
      ⟨13835, 14347, 1024, 35, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od5_s2_53 :
    pcp045_odBoxOk 5
      ⟨14347, 14859, 1024, 34, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od5_s2_54 :
    pcp045_odBoxOk 5
      ⟨14859, 15371, 1024, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od5_s2_55 :
    pcp045_odBoxOk 5
      ⟨15371, 15883, 1024, 33, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od5_s2_56 :
    pcp045_odBoxOk 5
      ⟨15883, 16395, 1024, 33, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od5_s2_57 :
    pcp045_odBoxOk 5
      ⟨16395, 16907, 1024, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od5_s2_58 :
    pcp045_odBoxOk 5
      ⟨16907, 17419, 1024, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od5_s2_59 :
    pcp045_odBoxOk 5
      ⟨17419, 17931, 1024, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od5_s2_60 :
    pcp045_odBoxOk 5
      ⟨17931, 18443, 1024, 31, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp045_od5_s2_61 :
    pcp045_odBoxOk 5
      ⟨18443, 18955, 1024, 30, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp045_od5_s2_62 :
    pcp045_odBoxOk 5
      ⟨18955, 19467, 1024, 30, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp045_od5_s2_63 :
    pcp045_odBoxOk 5
      ⟨19467, 19979, 1024, 29, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp045_od5_s2_64 :
    pcp045_odBoxOk 5
      ⟨19979, 20491, 1024, 29, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp045_od5_s2_65 :
    pcp045_odBoxOk 5
      ⟨20491, 21003, 1024, 28, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp045_od5_s2_66 :
    pcp045_odBoxOk 5
      ⟨21003, 21515, 1024, 28, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp045_od5_s2_67 :
    pcp045_odBoxOk 5
      ⟨21515, 22027, 1024, 27, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp045_od5_s2_68 :
    pcp045_odBoxOk 5
      ⟨22027, 22539, 1024, 27, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp045_od5_s2_69 :
    pcp045_odBoxOk 5
      ⟨22539, 23563, 1024, 26, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od5_s2_70 :
    pcp045_odBoxOk 5
      ⟨23563, 24587, 1024, 25, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp045_od5_s2_71 :
    pcp045_odBoxOk 5
      ⟨24587, 25611, 1024, 24, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp045_od5_s2_72 :
    pcp045_odBoxOk 5
      ⟨25611, 26635, 1024, 23, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp045_od5_s2_73 :
    pcp045_odBoxOk 5
      ⟨26635, 27659, 1024, 22, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp045_od5_s2_74 :
    pcp045_odBoxOk 5
      ⟨27659, 28683, 1024, 21, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp045_od5_s2_75 :
    pcp045_odBoxOk 5
      ⟨28683, 29707, 1024, 20, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp045_od5_s2_76 :
    pcp045_odBoxOk 5
      ⟨29707, 30731, 1024, 19, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp045_od5_s2_77 :
    pcp045_odBoxOk 5
      ⟨30731, 31755, 1024, 18, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp045_od5_s2_78 :
    pcp045_odBoxOk 5
      ⟨31755, 32779, 1024, 17, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp045_od5_s2_79 :
    pcp045_odBoxOk 5
      ⟨32779, 33803, 1024, 16, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp045_od5_s2_80 :
    pcp045_odBoxOk 5
      ⟨33803, 34827, 1024, 15, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp045_od5_s2_81 :
    pcp045_odBoxOk 5
      ⟨34827, 36875, 1024, 14, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od5_s2_82 :
    pcp045_odBoxOk 5
      ⟨36875, 38923, 1024, 12, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp045_od5_s2_83 :
    pcp045_odBoxOk 5
      ⟨38923, 40971, 1024, 10, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp045_od5_s2_84 :
    pcp045_odBoxOk 5
      ⟨40971, 43019, 1024, 8, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp045_od5_s2_85 :
    pcp045_odBoxOk 5
      ⟨43019, 45067, 1024, 6, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp045_od5_s2_86 :
    pcp045_odBoxOk 5
      ⟨90134, 94219, 2048, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp045_od5_s2_87 :
    pcp045_odBoxOk 5
      ⟨94219, 98304, 2048, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp045_od5_s2_boxes_c0 : List OddFastBox :=
  [⟨7199, 7203, 1024, 47, 13, 1, false⟩, ⟨7203, 7211, 1024, 41, 13, 1, false⟩,
   ⟨7211, 7227, 1024, 41, 16, 2, false⟩, ⟨7227, 7243, 1024, 41, 13, 1, false⟩,
   ⟨7243, 7259, 1024, 41, 12, 1, false⟩, ⟨7259, 7275, 1024, 41, 12, 1, false⟩,
   ⟨7275, 7291, 1024, 41, 12, 1, false⟩, ⟨7291, 7307, 1024, 41, 11, 1, false⟩,
   ⟨7307, 7339, 1024, 41, 14, 1, false⟩, ⟨7339, 7371, 1024, 41, 12, 1, false⟩,
   ⟨7371, 7403, 1024, 41, 11, 1, false⟩, ⟨7403, 7435, 1024, 41, 11, 1, false⟩,
   ⟨7435, 7467, 1024, 41, 10, 1, false⟩, ⟨7467, 7499, 1024, 41, 10, 1, false⟩,
   ⟨7499, 7531, 1024, 41, 10, 1, false⟩, ⟨7531, 7563, 1024, 41, 10, 1, false⟩,
   ⟨7563, 7627, 1024, 41, 11, 1, false⟩, ⟨7627, 7691, 1024, 41, 10, 1, false⟩,
   ⟨7691, 7755, 1024, 41, 10, 1, false⟩, ⟨7755, 7819, 1024, 41, 9, 1, false⟩,
   ⟨7819, 7883, 1024, 41, 9, 1, false⟩, ⟨7883, 7947, 1024, 41, 8, 1, false⟩,
   ⟨7947, 8011, 1024, 41, 8, 1, false⟩, ⟨8011, 8075, 1024, 41, 8, 1, false⟩,
   ⟨8075, 8203, 1024, 41, 12, 1, false⟩, ⟨8203, 8331, 1024, 40, 9, 1, false⟩,
   ⟨8331, 8459, 1024, 40, 8, 1, false⟩, ⟨8459, 8587, 1024, 40, 8, 1, false⟩,
   ⟨8587, 8715, 1024, 40, 7, 1, false⟩, ⟨8715, 8843, 1024, 40, 7, 1, false⟩,
   ⟨8843, 8971, 1024, 40, 7, 1, false⟩, ⟨8971, 9099, 1024, 40, 7, 1, false⟩,
   ⟨9099, 9227, 1024, 40, 7, 1, false⟩, ⟨9227, 9355, 1024, 39, 6, 1, false⟩,
   ⟨9355, 9483, 1024, 39, 6, 1, false⟩, ⟨9483, 9739, 1024, 39, 9, 1, false⟩,
   ⟨9739, 9995, 1024, 39, 7, 1, false⟩, ⟨9995, 10251, 1024, 39, 7, 1, false⟩,
   ⟨10251, 10507, 1024, 38, 7, 1, false⟩, ⟨10507, 10763, 1024, 38, 6, 1, false⟩,
   ⟨10763, 11019, 1024, 38, 6, 1, false⟩, ⟨11019, 11275, 1024, 38, 6, 1, false⟩,
   ⟨11275, 11531, 1024, 37, 6, 1, false⟩, ⟨11531, 11787, 1024, 37, 5, 1, false⟩,
   ⟨11787, 12043, 1024, 37, 5, 1, false⟩, ⟨12043, 12299, 1024, 37, 5, 1, false⟩,
   ⟨12299, 12555, 1024, 36, 5, 1, false⟩, ⟨12555, 12811, 1024, 36, 5, 1, false⟩,
   ⟨12811, 13067, 1024, 36, 5, 1, false⟩, ⟨13067, 13323, 1024, 36, 5, 1, false⟩,
   ⟨13323, 13579, 1024, 35, 5, 1, false⟩, ⟨13579, 13835, 1024, 35, 5, 1, false⟩,
   ⟨13835, 14347, 1024, 35, 8, 1, false⟩, ⟨14347, 14859, 1024, 34, 7, 1, false⟩,
   ⟨14859, 15371, 1024, 34, 6, 1, false⟩, ⟨15371, 15883, 1024, 33, 6, 1, false⟩,
   ⟨15883, 16395, 1024, 33, 6, 1, false⟩, ⟨16395, 16907, 1024, 32, 5, 1, false⟩,
   ⟨16907, 17419, 1024, 32, 5, 1, false⟩, ⟨17419, 17931, 1024, 31, 5, 1, false⟩]
def pcp045_od5_s2_boxes_c1 : List OddFastBox :=
  [⟨17931, 18443, 1024, 31, 7, 0, false⟩, ⟨18443, 18955, 1024, 30, 6, 0, false⟩,
   ⟨18955, 19467, 1024, 30, 5, 0, false⟩, ⟨19467, 19979, 1024, 29, 5, 0, false⟩,
   ⟨19979, 20491, 1024, 29, 5, 0, false⟩, ⟨20491, 21003, 1024, 28, 5, 0, false⟩,
   ⟨21003, 21515, 1024, 28, 5, 0, false⟩, ⟨21515, 22027, 1024, 27, 4, 0, false⟩,
   ⟨22027, 22539, 1024, 27, 4, 0, false⟩, ⟨22539, 23563, 1024, 26, 7, 1, false⟩,
   ⟨23563, 24587, 1024, 25, 7, 0, false⟩, ⟨24587, 25611, 1024, 24, 5, 0, false⟩,
   ⟨25611, 26635, 1024, 23, 5, 0, false⟩, ⟨26635, 27659, 1024, 22, 5, 0, false⟩,
   ⟨27659, 28683, 1024, 21, 5, 0, false⟩, ⟨28683, 29707, 1024, 20, 5, 0, false⟩,
   ⟨29707, 30731, 1024, 19, 4, 0, false⟩, ⟨30731, 31755, 1024, 18, 4, 0, false⟩,
   ⟨31755, 32779, 1024, 17, 4, 0, false⟩, ⟨32779, 33803, 1024, 16, 4, 0, false⟩,
   ⟨33803, 34827, 1024, 15, 4, 0, false⟩, ⟨34827, 36875, 1024, 14, 8, 1, false⟩,
   ⟨36875, 38923, 1024, 12, 6, 0, false⟩, ⟨38923, 40971, 1024, 10, 5, 0, false⟩,
   ⟨40971, 43019, 1024, 8, 5, 0, false⟩, ⟨43019, 45067, 1024, 6, 5, 0, false⟩,
   ⟨90134, 94219, 2048, 4, 4, 0, false⟩, ⟨94219, 98304, 2048, 2, 2, 0, false⟩]
def pcp045_od5_s2_boxes : List OddFastBox :=
  pcp045_od5_s2_boxes_c0 ++ pcp045_od5_s2_boxes_c1
private theorem pcp045_od5_s2_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp045_pPos pcp045_pNeg pcp045_pPosCol pcp045_pNegCol
      515 517 1383 1386 1000 5 48 1 98304 2048
      17931 1024 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp045_pPos pcp045_pNeg pcp045_pPosCol pcp045_pNegCol
      515 517 1383 1386 1000 5 48 1 98304 2048
      7199 1024 (pcp045_od5_s2_boxes_c0 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp045_od5_s2_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od5_s2_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od5_s2_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od5_s2_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od5_s2_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od5_s2_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od5_s2_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od5_s2_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od5_s2_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od5_s2_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od5_s2_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od5_s2_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od5_s2_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od5_s2_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od5_s2_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od5_s2_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od5_s2_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od5_s2_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od5_s2_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od5_s2_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od5_s2_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od5_s2_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od5_s2_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od5_s2_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od5_s2_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od5_s2_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od5_s2_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od5_s2_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od5_s2_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od5_s2_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od5_s2_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od5_s2_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od5_s2_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od5_s2_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od5_s2_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od5_s2_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od5_s2_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od5_s2_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od5_s2_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od5_s2_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od5_s2_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od5_s2_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od5_s2_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od5_s2_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od5_s2_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od5_s2_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od5_s2_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od5_s2_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od5_s2_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od5_s2_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od5_s2_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od5_s2_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od5_s2_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od5_s2_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od5_s2_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od5_s2_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od5_s2_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od5_s2_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od5_s2_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od5_s2_59 <|
  hr
private theorem pcp045_od5_s2_ok_last :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp045_pPos pcp045_pNeg pcp045_pPosCol pcp045_pNegCol
      515 517 1383 1386 1000 5 48 1 98304 2048
      17931 1024 pcp045_od5_s2_boxes_c1 = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp045_od5_s2_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od5_s2_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od5_s2_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od5_s2_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od5_s2_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od5_s2_65 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od5_s2_66 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od5_s2_67 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od5_s2_68 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od5_s2_69 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od5_s2_70 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od5_s2_71 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od5_s2_72 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od5_s2_73 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od5_s2_74 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od5_s2_75 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od5_s2_76 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od5_s2_77 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od5_s2_78 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od5_s2_79 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od5_s2_80 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od5_s2_81 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od5_s2_82 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od5_s2_83 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od5_s2_84 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od5_s2_85 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od5_s2_86 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od5_s2_87 <|
  checkOddSegFast_nil (by decide)
theorem pcp045_od5_s2_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp045_pPos pcp045_pNeg pcp045_pPosCol pcp045_pNegCol
      515 517 1383 1386 1000 5 48 1 98304 2048
      7199 1024 pcp045_od5_s2_boxes = true :=
  pcp045_od5_s2_ok_s0 <|
  pcp045_od5_s2_ok_last

theorem pcp045_od5_s2 :
    OnRect 515 517 1383 1386 1000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp045_alpha 48 1 5
        7199 1024 98304 2048) :=
  pcp045_oddSeg 5 7199 1024 (by decide) 98304 2048 (by decide)
    pcp045_od5_s2_boxes rfl pcp045_od5_s2_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
