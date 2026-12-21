/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP017Core

/-!
# Parent Odd Continuum Chunk 5 for `[517/1000,324/625]x[2767/2000,5549/4000]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp017_od5_s0_0 :
    pcp017_odBoxOk 5
      ⟨96, 97, 16, 42, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp017_od5_s0_1 :
    pcp017_odBoxOk 5
      ⟨97, 98, 16, 42, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp017_od5_s0_2 :
    pcp017_odBoxOk 5
      ⟨196, 197, 32, 42, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp017_od5_s0_3 :
    pcp017_odBoxOk 5
      ⟨197, 198, 32, 42, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp017_od5_s0_4 :
    pcp017_odBoxOk 5
      ⟨198, 199, 32, 42, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp017_od5_s0_5 :
    pcp017_odBoxOk 5
      ⟨398, 399, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp017_od5_s0_6 :
    pcp017_odBoxOk 5
      ⟨399, 400, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp017_od5_s0_7 :
    pcp017_odBoxOk 5
      ⟨400, 401, 64, 42, 14, 1, true⟩ = true := by
  decide +kernel
theorem pcp017_od5_s0_8 :
    pcp017_odBoxOk 5
      ⟨802, 803, 128, 42, 14, 1, true⟩ = true := by
  decide +kernel
theorem pcp017_od5_s0_9 :
    pcp017_odBoxOk 5
      ⟨1606, 1607, 256, 48, 14, 4, true⟩ = true := by
  decide +kernel
theorem pcp017_od5_s0_10 :
    pcp017_odBoxOk 5
      ⟨3214, 3215, 512, 48, 14, 4, true⟩ = true := by
  decide +kernel
theorem pcp017_od5_s0_11 :
    pcp017_odBoxOk 5
      ⟨6430, 6431, 1024, 48, 16, 4, true⟩ = true := by
  decide +kernel
def pcp017_od5_s0_boxes : List OddFastBox :=
  [⟨96, 97, 16, 42, 10, 1, true⟩, ⟨97, 98, 16, 42, 13, 1, true⟩, ⟨196, 197, 32, 42, 11, 1, true⟩,
   ⟨197, 198, 32, 42, 11, 1, true⟩, ⟨198, 199, 32, 42, 12, 1, true⟩,
   ⟨398, 399, 64, 42, 12, 1, true⟩, ⟨399, 400, 64, 42, 12, 1, true⟩,
   ⟨400, 401, 64, 42, 14, 1, true⟩, ⟨802, 803, 128, 42, 14, 1, true⟩,
   ⟨1606, 1607, 256, 48, 14, 4, true⟩, ⟨3214, 3215, 512, 48, 14, 4, true⟩,
   ⟨6430, 6431, 1024, 48, 16, 4, true⟩]
theorem pcp017_od5_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp017_pPos pcp017_pNeg pcp017_pPosCol pcp017_pNegCol
      10340 10368 27670 27745 20000 5 48 1 6431 1024 96 16 pcp017_od5_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp017_od5_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od5_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od5_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od5_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od5_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od5_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od5_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od5_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od5_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od5_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od5_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od5_s0_11 <|
  checkOddSegFast_nil (by decide)

theorem pcp017_od5_s0 :
    OnRect 10340 10368 27670 27745 20000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp017_alpha 48 1 5
        96 16 6431 1024) :=
  pcp017_oddSeg 5 96 16 (by decide) 6431 1024 (by decide)
    pcp017_od5_s0_boxes rfl pcp017_od5_s0_ok

theorem pcp017_od5_s1_0 :
    pcp017_odBoxOk 5
      ⟨6591, 6593, 1024, 48, 14, 1, true⟩ = true := by
  decide +kernel
theorem pcp017_od5_s1_1 :
    pcp017_odBoxOk 5
      ⟨6593, 6597, 1024, 48, 14, 1, true⟩ = true := by
  decide +kernel
theorem pcp017_od5_s1_2 :
    pcp017_odBoxOk 5
      ⟨6597, 6605, 1024, 42, 14, 1, true⟩ = true := by
  decide +kernel
theorem pcp017_od5_s1_3 :
    pcp017_odBoxOk 5
      ⟨6605, 6621, 1024, 42, 15, 1, true⟩ = true := by
  decide +kernel
theorem pcp017_od5_s1_4 :
    pcp017_odBoxOk 5
      ⟨6621, 6637, 1024, 42, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp017_od5_s1_5 :
    pcp017_odBoxOk 5
      ⟨6637, 6653, 1024, 42, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp017_od5_s1_6 :
    pcp017_odBoxOk 5
      ⟨6653, 6669, 1024, 42, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp017_od5_s1_7 :
    pcp017_odBoxOk 5
      ⟨6669, 6685, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od5_s1_8 :
    pcp017_odBoxOk 5
      ⟨6685, 6701, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od5_s1_9 :
    pcp017_odBoxOk 5
      ⟨6701, 6717, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od5_s1_10 :
    pcp017_odBoxOk 5
      ⟨6717, 6733, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od5_s1_11 :
    pcp017_odBoxOk 5
      ⟨6733, 6749, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od5_s1_12 :
    pcp017_odBoxOk 5
      ⟨6749, 6765, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od5_s1_13 :
    pcp017_odBoxOk 5
      ⟨6765, 6781, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od5_s1_14 :
    pcp017_odBoxOk 5
      ⟨6781, 6797, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od5_s1_15 :
    pcp017_odBoxOk 5
      ⟨6797, 6813, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od5_s1_16 :
    pcp017_odBoxOk 5
      ⟨6813, 6829, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od5_s1_17 :
    pcp017_odBoxOk 5
      ⟨6829, 6845, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od5_s1_18 :
    pcp017_odBoxOk 5
      ⟨6845, 6861, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od5_s1_19 :
    pcp017_odBoxOk 5
      ⟨6861, 6877, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od5_s1_20 :
    pcp017_odBoxOk 5
      ⟨6877, 6893, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od5_s1_21 :
    pcp017_odBoxOk 5
      ⟨6893, 6909, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od5_s1_22 :
    pcp017_odBoxOk 5
      ⟨6909, 6925, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od5_s1_23 :
    pcp017_odBoxOk 5
      ⟨6925, 6941, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od5_s1_24 :
    pcp017_odBoxOk 5
      ⟨6941, 6957, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od5_s1_25 :
    pcp017_odBoxOk 5
      ⟨6957, 6973, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od5_s1_26 :
    pcp017_odBoxOk 5
      ⟨6973, 6989, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od5_s1_27 :
    pcp017_odBoxOk 5
      ⟨6989, 7005, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od5_s1_28 :
    pcp017_odBoxOk 5
      ⟨7005, 7021, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od5_s1_29 :
    pcp017_odBoxOk 5
      ⟨7021, 7037, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od5_s1_30 :
    pcp017_odBoxOk 5
      ⟨7037, 7053, 1024, 42, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od5_s1_31 :
    pcp017_odBoxOk 5
      ⟨7053, 7061, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od5_s1_32 :
    pcp017_odBoxOk 5
      ⟨7061, 7069, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od5_s1_33 :
    pcp017_odBoxOk 5
      ⟨7069, 7077, 1024, 42, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od5_s1_34 :
    pcp017_odBoxOk 5
      ⟨7077, 7081, 1024, 48, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od5_s1_35 :
    pcp017_odBoxOk 5
      ⟨7081, 7085, 1024, 48, 16, 2, false⟩ = true := by
  decide +kernel
def pcp017_od5_s1_boxes : List OddFastBox :=
  [⟨6591, 6593, 1024, 48, 14, 1, true⟩, ⟨6593, 6597, 1024, 48, 14, 1, true⟩,
   ⟨6597, 6605, 1024, 42, 14, 1, true⟩, ⟨6605, 6621, 1024, 42, 15, 1, true⟩,
   ⟨6621, 6637, 1024, 42, 13, 1, true⟩, ⟨6637, 6653, 1024, 42, 13, 1, true⟩,
   ⟨6653, 6669, 1024, 42, 12, 1, true⟩, ⟨6669, 6685, 1024, 42, 12, 1, false⟩,
   ⟨6685, 6701, 1024, 42, 12, 1, false⟩, ⟨6701, 6717, 1024, 42, 12, 1, false⟩,
   ⟨6717, 6733, 1024, 42, 12, 1, false⟩, ⟨6733, 6749, 1024, 42, 12, 1, false⟩,
   ⟨6749, 6765, 1024, 42, 12, 1, false⟩, ⟨6765, 6781, 1024, 42, 12, 1, false⟩,
   ⟨6781, 6797, 1024, 42, 12, 1, false⟩, ⟨6797, 6813, 1024, 42, 11, 1, false⟩,
   ⟨6813, 6829, 1024, 42, 11, 1, false⟩, ⟨6829, 6845, 1024, 42, 11, 1, false⟩,
   ⟨6845, 6861, 1024, 42, 11, 1, false⟩, ⟨6861, 6877, 1024, 42, 11, 1, false⟩,
   ⟨6877, 6893, 1024, 42, 11, 1, false⟩, ⟨6893, 6909, 1024, 42, 12, 1, false⟩,
   ⟨6909, 6925, 1024, 42, 12, 1, false⟩, ⟨6925, 6941, 1024, 42, 12, 1, false⟩,
   ⟨6941, 6957, 1024, 42, 12, 1, false⟩, ⟨6957, 6973, 1024, 42, 12, 1, false⟩,
   ⟨6973, 6989, 1024, 42, 12, 1, false⟩, ⟨6989, 7005, 1024, 42, 12, 1, false⟩,
   ⟨7005, 7021, 1024, 42, 12, 1, false⟩, ⟨7021, 7037, 1024, 42, 13, 1, false⟩,
   ⟨7037, 7053, 1024, 42, 14, 1, false⟩, ⟨7053, 7061, 1024, 42, 13, 1, false⟩,
   ⟨7061, 7069, 1024, 42, 13, 1, false⟩, ⟨7069, 7077, 1024, 42, 14, 1, false⟩,
   ⟨7077, 7081, 1024, 48, 14, 1, false⟩, ⟨7081, 7085, 1024, 48, 16, 2, false⟩]
theorem pcp017_od5_s1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp017_pPos pcp017_pNeg pcp017_pPosCol pcp017_pNegCol
      10340 10368 27670 27745 20000 5 48 1 7085 1024 6591 1024 pcp017_od5_s1_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp017_od5_s1_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od5_s1_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od5_s1_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od5_s1_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od5_s1_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od5_s1_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od5_s1_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od5_s1_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od5_s1_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od5_s1_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od5_s1_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od5_s1_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od5_s1_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od5_s1_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od5_s1_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od5_s1_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od5_s1_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od5_s1_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od5_s1_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od5_s1_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od5_s1_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od5_s1_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od5_s1_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od5_s1_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od5_s1_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od5_s1_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od5_s1_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od5_s1_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od5_s1_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od5_s1_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od5_s1_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od5_s1_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od5_s1_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od5_s1_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od5_s1_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od5_s1_35 <|
  checkOddSegFast_nil (by decide)

theorem pcp017_od5_s1 :
    OnRect 10340 10368 27670 27745 20000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp017_alpha 48 1 5
        6591 1024 7085 1024) :=
  pcp017_oddSeg 5 6591 1024 (by decide) 7085 1024 (by decide)
    pcp017_od5_s1_boxes rfl pcp017_od5_s1_ok

theorem pcp017_od5_s2_0 :
    pcp017_odBoxOk 5
      ⟨7309, 7317, 1024, 41, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od5_s2_1 :
    pcp017_odBoxOk 5
      ⟨7317, 7333, 1024, 41, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od5_s2_2 :
    pcp017_odBoxOk 5
      ⟨7333, 7349, 1024, 41, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od5_s2_3 :
    pcp017_odBoxOk 5
      ⟨7349, 7365, 1024, 41, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od5_s2_4 :
    pcp017_odBoxOk 5
      ⟨7365, 7381, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od5_s2_5 :
    pcp017_odBoxOk 5
      ⟨7381, 7413, 1024, 41, 16, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od5_s2_6 :
    pcp017_odBoxOk 5
      ⟨7413, 7445, 1024, 41, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od5_s2_7 :
    pcp017_odBoxOk 5
      ⟨7445, 7477, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od5_s2_8 :
    pcp017_odBoxOk 5
      ⟨7477, 7509, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od5_s2_9 :
    pcp017_odBoxOk 5
      ⟨7509, 7541, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od5_s2_10 :
    pcp017_odBoxOk 5
      ⟨7541, 7573, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od5_s2_11 :
    pcp017_odBoxOk 5
      ⟨7573, 7605, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od5_s2_12 :
    pcp017_odBoxOk 5
      ⟨7605, 7669, 1024, 41, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od5_s2_13 :
    pcp017_odBoxOk 5
      ⟨7669, 7733, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od5_s2_14 :
    pcp017_odBoxOk 5
      ⟨7733, 7797, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od5_s2_15 :
    pcp017_odBoxOk 5
      ⟨7797, 7861, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od5_s2_16 :
    pcp017_odBoxOk 5
      ⟨7861, 7925, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od5_s2_17 :
    pcp017_odBoxOk 5
      ⟨7925, 7989, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od5_s2_18 :
    pcp017_odBoxOk 5
      ⟨7989, 8053, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od5_s2_19 :
    pcp017_odBoxOk 5
      ⟨8053, 8117, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od5_s2_20 :
    pcp017_odBoxOk 5
      ⟨8117, 8181, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od5_s2_21 :
    pcp017_odBoxOk 5
      ⟨8181, 8309, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od5_s2_22 :
    pcp017_odBoxOk 5
      ⟨8309, 8437, 1024, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od5_s2_23 :
    pcp017_odBoxOk 5
      ⟨8437, 8565, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od5_s2_24 :
    pcp017_odBoxOk 5
      ⟨8565, 8693, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od5_s2_25 :
    pcp017_odBoxOk 5
      ⟨8693, 8821, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od5_s2_26 :
    pcp017_odBoxOk 5
      ⟨8821, 8949, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od5_s2_27 :
    pcp017_odBoxOk 5
      ⟨8949, 9077, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od5_s2_28 :
    pcp017_odBoxOk 5
      ⟨9077, 9205, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od5_s2_29 :
    pcp017_odBoxOk 5
      ⟨9205, 9333, 1024, 40, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od5_s2_30 :
    pcp017_odBoxOk 5
      ⟨9333, 9461, 1024, 39, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od5_s2_31 :
    pcp017_odBoxOk 5
      ⟨9461, 9589, 1024, 39, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od5_s2_32 :
    pcp017_odBoxOk 5
      ⟨9589, 9845, 1024, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od5_s2_33 :
    pcp017_odBoxOk 5
      ⟨9845, 10101, 1024, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od5_s2_34 :
    pcp017_odBoxOk 5
      ⟨10101, 10357, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od5_s2_35 :
    pcp017_odBoxOk 5
      ⟨10357, 10613, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od5_s2_36 :
    pcp017_odBoxOk 5
      ⟨10613, 10869, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od5_s2_37 :
    pcp017_odBoxOk 5
      ⟨10869, 11125, 1024, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od5_s2_38 :
    pcp017_odBoxOk 5
      ⟨11125, 11381, 1024, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od5_s2_39 :
    pcp017_odBoxOk 5
      ⟨11381, 11637, 1024, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od5_s2_40 :
    pcp017_odBoxOk 5
      ⟨11637, 11893, 1024, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od5_s2_41 :
    pcp017_odBoxOk 5
      ⟨11893, 12149, 1024, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od5_s2_42 :
    pcp017_odBoxOk 5
      ⟨12149, 12405, 1024, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od5_s2_43 :
    pcp017_odBoxOk 5
      ⟨12405, 12661, 1024, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od5_s2_44 :
    pcp017_odBoxOk 5
      ⟨12661, 12917, 1024, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od5_s2_45 :
    pcp017_odBoxOk 5
      ⟨12917, 13173, 1024, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od5_s2_46 :
    pcp017_odBoxOk 5
      ⟨13173, 13429, 1024, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od5_s2_47 :
    pcp017_odBoxOk 5
      ⟨13429, 13685, 1024, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od5_s2_48 :
    pcp017_odBoxOk 5
      ⟨13685, 13941, 1024, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od5_s2_49 :
    pcp017_odBoxOk 5
      ⟨13941, 14453, 1024, 35, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od5_s2_50 :
    pcp017_odBoxOk 5
      ⟨14453, 14965, 1024, 34, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od5_s2_51 :
    pcp017_odBoxOk 5
      ⟨14965, 15477, 1024, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od5_s2_52 :
    pcp017_odBoxOk 5
      ⟨15477, 15989, 1024, 33, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od5_s2_53 :
    pcp017_odBoxOk 5
      ⟨15989, 16501, 1024, 33, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od5_s2_54 :
    pcp017_odBoxOk 5
      ⟨16501, 17013, 1024, 32, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od5_s2_55 :
    pcp017_odBoxOk 5
      ⟨17013, 17525, 1024, 32, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od5_s2_56 :
    pcp017_odBoxOk 5
      ⟨17525, 18037, 1024, 31, 10, 0, false⟩ = true := by
  decide +kernel
theorem pcp017_od5_s2_57 :
    pcp017_odBoxOk 5
      ⟨18037, 18549, 1024, 31, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp017_od5_s2_58 :
    pcp017_odBoxOk 5
      ⟨18549, 19061, 1024, 30, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp017_od5_s2_59 :
    pcp017_odBoxOk 5
      ⟨19061, 19573, 1024, 30, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp017_od5_s2_60 :
    pcp017_odBoxOk 5
      ⟨19573, 20085, 1024, 29, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp017_od5_s2_61 :
    pcp017_odBoxOk 5
      ⟨20085, 20597, 1024, 29, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp017_od5_s2_62 :
    pcp017_odBoxOk 5
      ⟨20597, 21109, 1024, 28, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp017_od5_s2_63 :
    pcp017_odBoxOk 5
      ⟨21109, 22133, 1024, 28, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od5_s2_64 :
    pcp017_odBoxOk 5
      ⟨22133, 23157, 1024, 27, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp017_od5_s2_65 :
    pcp017_odBoxOk 5
      ⟨23157, 24181, 1024, 26, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp017_od5_s2_66 :
    pcp017_odBoxOk 5
      ⟨24181, 25205, 1024, 25, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp017_od5_s2_67 :
    pcp017_odBoxOk 5
      ⟨25205, 26229, 1024, 24, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp017_od5_s2_68 :
    pcp017_odBoxOk 5
      ⟨26229, 27253, 1024, 23, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp017_od5_s2_69 :
    pcp017_odBoxOk 5
      ⟨27253, 28277, 1024, 22, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp017_od5_s2_70 :
    pcp017_odBoxOk 5
      ⟨28277, 29301, 1024, 21, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp017_od5_s2_71 :
    pcp017_odBoxOk 5
      ⟨29301, 30325, 1024, 20, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp017_od5_s2_72 :
    pcp017_odBoxOk 5
      ⟨30325, 31349, 1024, 19, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp017_od5_s2_73 :
    pcp017_odBoxOk 5
      ⟨31349, 33397, 1024, 18, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp017_od5_s2_74 :
    pcp017_odBoxOk 5
      ⟨33397, 35445, 1024, 16, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp017_od5_s2_75 :
    pcp017_odBoxOk 5
      ⟨35445, 37493, 1024, 14, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp017_od5_s2_76 :
    pcp017_odBoxOk 5
      ⟨37493, 39541, 1024, 12, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp017_od5_s2_77 :
    pcp017_odBoxOk 5
      ⟨39541, 41589, 1024, 10, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp017_od5_s2_78 :
    pcp017_odBoxOk 5
      ⟨41589, 43637, 1024, 8, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp017_od5_s2_79 :
    pcp017_odBoxOk 5
      ⟨43637, 45685, 1024, 6, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp017_od5_s2_80 :
    pcp017_odBoxOk 5
      ⟨45685, 49152, 1024, 4, 4, 0, false⟩ = true := by
  decide +kernel
def pcp017_od5_s2_boxes_c0 : List OddFastBox :=
  [⟨7309, 7317, 1024, 41, 13, 1, false⟩, ⟨7317, 7333, 1024, 41, 14, 1, false⟩,
   ⟨7333, 7349, 1024, 41, 12, 1, false⟩, ⟨7349, 7365, 1024, 41, 12, 1, false⟩,
   ⟨7365, 7381, 1024, 41, 11, 1, false⟩, ⟨7381, 7413, 1024, 41, 16, 1, false⟩,
   ⟨7413, 7445, 1024, 41, 12, 1, false⟩, ⟨7445, 7477, 1024, 41, 11, 1, false⟩,
   ⟨7477, 7509, 1024, 41, 10, 1, false⟩, ⟨7509, 7541, 1024, 41, 10, 1, false⟩,
   ⟨7541, 7573, 1024, 41, 10, 1, false⟩, ⟨7573, 7605, 1024, 41, 10, 1, false⟩,
   ⟨7605, 7669, 1024, 41, 12, 1, false⟩, ⟨7669, 7733, 1024, 41, 10, 1, false⟩,
   ⟨7733, 7797, 1024, 41, 10, 1, false⟩, ⟨7797, 7861, 1024, 41, 9, 1, false⟩,
   ⟨7861, 7925, 1024, 41, 9, 1, false⟩, ⟨7925, 7989, 1024, 41, 8, 1, false⟩,
   ⟨7989, 8053, 1024, 41, 8, 1, false⟩, ⟨8053, 8117, 1024, 41, 8, 1, false⟩,
   ⟨8117, 8181, 1024, 41, 8, 1, false⟩, ⟨8181, 8309, 1024, 41, 10, 1, false⟩,
   ⟨8309, 8437, 1024, 40, 9, 1, false⟩, ⟨8437, 8565, 1024, 40, 8, 1, false⟩,
   ⟨8565, 8693, 1024, 40, 8, 1, false⟩, ⟨8693, 8821, 1024, 40, 7, 1, false⟩,
   ⟨8821, 8949, 1024, 40, 7, 1, false⟩, ⟨8949, 9077, 1024, 40, 7, 1, false⟩,
   ⟨9077, 9205, 1024, 40, 7, 1, false⟩, ⟨9205, 9333, 1024, 40, 6, 1, false⟩,
   ⟨9333, 9461, 1024, 39, 6, 1, false⟩, ⟨9461, 9589, 1024, 39, 6, 1, false⟩,
   ⟨9589, 9845, 1024, 39, 8, 1, false⟩, ⟨9845, 10101, 1024, 39, 8, 1, false⟩,
   ⟨10101, 10357, 1024, 39, 7, 1, false⟩, ⟨10357, 10613, 1024, 38, 7, 1, false⟩,
   ⟨10613, 10869, 1024, 38, 7, 1, false⟩, ⟨10869, 11125, 1024, 38, 6, 1, false⟩,
   ⟨11125, 11381, 1024, 38, 6, 1, false⟩, ⟨11381, 11637, 1024, 37, 6, 1, false⟩,
   ⟨11637, 11893, 1024, 37, 6, 1, false⟩, ⟨11893, 12149, 1024, 37, 6, 1, false⟩,
   ⟨12149, 12405, 1024, 37, 6, 1, false⟩, ⟨12405, 12661, 1024, 36, 6, 1, false⟩,
   ⟨12661, 12917, 1024, 36, 6, 1, false⟩, ⟨12917, 13173, 1024, 36, 5, 1, false⟩,
   ⟨13173, 13429, 1024, 36, 5, 1, false⟩, ⟨13429, 13685, 1024, 35, 5, 1, false⟩,
   ⟨13685, 13941, 1024, 35, 5, 1, false⟩, ⟨13941, 14453, 1024, 35, 9, 1, false⟩,
   ⟨14453, 14965, 1024, 34, 7, 1, false⟩, ⟨14965, 15477, 1024, 34, 6, 1, false⟩,
   ⟨15477, 15989, 1024, 33, 6, 1, false⟩, ⟨15989, 16501, 1024, 33, 6, 1, false⟩,
   ⟨16501, 17013, 1024, 32, 6, 1, false⟩, ⟨17013, 17525, 1024, 32, 6, 1, false⟩,
   ⟨17525, 18037, 1024, 31, 10, 0, false⟩, ⟨18037, 18549, 1024, 31, 6, 0, false⟩,
   ⟨18549, 19061, 1024, 30, 6, 0, false⟩, ⟨19061, 19573, 1024, 30, 5, 0, false⟩]
def pcp017_od5_s2_boxes_c1 : List OddFastBox :=
  [⟨19573, 20085, 1024, 29, 5, 0, false⟩, ⟨20085, 20597, 1024, 29, 5, 0, false⟩,
   ⟨20597, 21109, 1024, 28, 5, 0, false⟩, ⟨21109, 22133, 1024, 28, 7, 1, false⟩,
   ⟨22133, 23157, 1024, 27, 6, 0, false⟩, ⟨23157, 24181, 1024, 26, 6, 0, false⟩,
   ⟨24181, 25205, 1024, 25, 5, 0, false⟩, ⟨25205, 26229, 1024, 24, 5, 0, false⟩,
   ⟨26229, 27253, 1024, 23, 5, 0, false⟩, ⟨27253, 28277, 1024, 22, 5, 0, false⟩,
   ⟨28277, 29301, 1024, 21, 4, 0, false⟩, ⟨29301, 30325, 1024, 20, 4, 0, false⟩,
   ⟨30325, 31349, 1024, 19, 4, 0, false⟩, ⟨31349, 33397, 1024, 18, 7, 0, false⟩,
   ⟨33397, 35445, 1024, 16, 6, 0, false⟩, ⟨35445, 37493, 1024, 14, 5, 0, false⟩,
   ⟨37493, 39541, 1024, 12, 5, 0, false⟩, ⟨39541, 41589, 1024, 10, 5, 0, false⟩,
   ⟨41589, 43637, 1024, 8, 5, 0, false⟩, ⟨43637, 45685, 1024, 6, 4, 0, false⟩,
   ⟨45685, 49152, 1024, 4, 4, 0, false⟩]
def pcp017_od5_s2_boxes : List OddFastBox :=
  pcp017_od5_s2_boxes_c0 ++ pcp017_od5_s2_boxes_c1
private theorem pcp017_od5_s2_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp017_pPos pcp017_pNeg pcp017_pPosCol pcp017_pNegCol
      10340 10368 27670 27745 20000 5 48 1 49152 1024
      19573 1024 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp017_pPos pcp017_pNeg pcp017_pPosCol pcp017_pNegCol
      10340 10368 27670 27745 20000 5 48 1 49152 1024
      7309 1024 (pcp017_od5_s2_boxes_c0 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp017_od5_s2_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od5_s2_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od5_s2_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od5_s2_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od5_s2_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od5_s2_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od5_s2_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od5_s2_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od5_s2_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od5_s2_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od5_s2_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od5_s2_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od5_s2_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od5_s2_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od5_s2_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od5_s2_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od5_s2_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od5_s2_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od5_s2_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od5_s2_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od5_s2_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od5_s2_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od5_s2_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od5_s2_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od5_s2_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od5_s2_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od5_s2_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od5_s2_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od5_s2_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od5_s2_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od5_s2_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od5_s2_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od5_s2_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od5_s2_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od5_s2_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od5_s2_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od5_s2_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od5_s2_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od5_s2_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od5_s2_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od5_s2_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od5_s2_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od5_s2_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od5_s2_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od5_s2_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od5_s2_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od5_s2_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od5_s2_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od5_s2_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od5_s2_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od5_s2_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od5_s2_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od5_s2_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od5_s2_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od5_s2_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od5_s2_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od5_s2_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od5_s2_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od5_s2_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od5_s2_59 <|
  hr
private theorem pcp017_od5_s2_ok_last :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp017_pPos pcp017_pNeg pcp017_pPosCol pcp017_pNegCol
      10340 10368 27670 27745 20000 5 48 1 49152 1024
      19573 1024 pcp017_od5_s2_boxes_c1 = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp017_od5_s2_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od5_s2_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od5_s2_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od5_s2_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od5_s2_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od5_s2_65 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od5_s2_66 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od5_s2_67 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od5_s2_68 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od5_s2_69 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od5_s2_70 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od5_s2_71 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od5_s2_72 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od5_s2_73 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od5_s2_74 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od5_s2_75 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od5_s2_76 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od5_s2_77 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od5_s2_78 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od5_s2_79 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od5_s2_80 <|
  checkOddSegFast_nil (by decide)
theorem pcp017_od5_s2_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp017_pPos pcp017_pNeg pcp017_pPosCol pcp017_pNegCol
      10340 10368 27670 27745 20000 5 48 1 49152 1024
      7309 1024 pcp017_od5_s2_boxes = true :=
  pcp017_od5_s2_ok_s0 <|
  pcp017_od5_s2_ok_last

theorem pcp017_od5_s2 :
    OnRect 10340 10368 27670 27745 20000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp017_alpha 48 1 5
        7309 1024 49152 1024) :=
  pcp017_oddSeg 5 7309 1024 (by decide) 49152 1024 (by decide)
    pcp017_od5_s2_boxes rfl pcp017_od5_s2_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
