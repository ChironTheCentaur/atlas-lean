/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP021Core

/-!
# Parent Odd Continuum Chunk 5 for `[103/200,517/1000]x[1377/1000,2759/2000]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp021_od5_s0_0 :
    pcp021_odBoxOk 5
      ⟨96, 97, 16, 42, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp021_od5_s0_1 :
    pcp021_odBoxOk 5
      ⟨97, 98, 16, 42, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp021_od5_s0_2 :
    pcp021_odBoxOk 5
      ⟨196, 197, 32, 42, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp021_od5_s0_3 :
    pcp021_odBoxOk 5
      ⟨197, 198, 32, 42, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp021_od5_s0_4 :
    pcp021_odBoxOk 5
      ⟨198, 199, 32, 42, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp021_od5_s0_5 :
    pcp021_odBoxOk 5
      ⟨199, 200, 32, 42, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp021_od5_s0_6 :
    pcp021_odBoxOk 5
      ⟨400, 401, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp021_od5_s0_7 :
    pcp021_odBoxOk 5
      ⟨401, 402, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp021_od5_s0_8 :
    pcp021_odBoxOk 5
      ⟨402, 403, 64, 42, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp021_od5_s0_9 :
    pcp021_odBoxOk 5
      ⟨403, 404, 64, 42, 16, 1, true⟩ = true := by
  decide +kernel
theorem pcp021_od5_s0_10 :
    pcp021_odBoxOk 5
      ⟨808, 809, 128, 42, 15, 1, true⟩ = true := by
  decide +kernel
theorem pcp021_od5_s0_11 :
    pcp021_odBoxOk 5
      ⟨1618, 1619, 256, 48, 14, 4, true⟩ = true := by
  decide +kernel
theorem pcp021_od5_s0_12 :
    pcp021_odBoxOk 5
      ⟨1619, 1620, 256, 48, 15, 4, true⟩ = true := by
  decide +kernel
theorem pcp021_od5_s0_13 :
    pcp021_odBoxOk 5
      ⟨6480, 6481, 1024, 48, 16, 4, true⟩ = true := by
  decide +kernel
def pcp021_od5_s0_boxes : List OddFastBox :=
  [⟨96, 97, 16, 42, 10, 1, true⟩, ⟨97, 98, 16, 42, 11, 1, true⟩, ⟨196, 197, 32, 42, 10, 1, true⟩,
   ⟨197, 198, 32, 42, 11, 1, true⟩, ⟨198, 199, 32, 42, 12, 1, true⟩,
   ⟨199, 200, 32, 42, 13, 1, true⟩, ⟨400, 401, 64, 42, 12, 1, true⟩,
   ⟨401, 402, 64, 42, 12, 1, true⟩, ⟨402, 403, 64, 42, 13, 1, true⟩,
   ⟨403, 404, 64, 42, 16, 1, true⟩, ⟨808, 809, 128, 42, 15, 1, true⟩,
   ⟨1618, 1619, 256, 48, 14, 4, true⟩, ⟨1619, 1620, 256, 48, 15, 4, true⟩,
   ⟨6480, 6481, 1024, 48, 16, 4, true⟩]
theorem pcp021_od5_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp021_pPos pcp021_pNeg pcp021_pPosCol pcp021_pNegCol
      1030 1034 2754 2759 2000 5 48 1 6481 1024 96 16 pcp021_od5_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp021_od5_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od5_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od5_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od5_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od5_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od5_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od5_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od5_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od5_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od5_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od5_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od5_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od5_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od5_s0_13 <|
  checkOddSegFast_nil (by decide)

theorem pcp021_od5_s0 :
    OnRect 1030 1034 2754 2759 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp021_alpha 48 1 5
        96 16 6481 1024) :=
  pcp021_oddSeg 5 96 16 (by decide) 6481 1024 (by decide)
    pcp021_od5_s0_boxes rfl pcp021_od5_s0_ok

theorem pcp021_od5_s1_0 :
    pcp021_odBoxOk 5
      ⟨6609, 6611, 1024, 48, 14, 1, true⟩ = true := by
  decide +kernel
theorem pcp021_od5_s1_1 :
    pcp021_odBoxOk 5
      ⟨6611, 6615, 1024, 48, 14, 1, true⟩ = true := by
  decide +kernel
theorem pcp021_od5_s1_2 :
    pcp021_odBoxOk 5
      ⟨6615, 6623, 1024, 42, 14, 1, true⟩ = true := by
  decide +kernel
theorem pcp021_od5_s1_3 :
    pcp021_odBoxOk 5
      ⟨6623, 6639, 1024, 42, 16, 4, true⟩ = true := by
  decide +kernel
theorem pcp021_od5_s1_4 :
    pcp021_odBoxOk 5
      ⟨6639, 6655, 1024, 42, 14, 1, true⟩ = true := by
  decide +kernel
theorem pcp021_od5_s1_5 :
    pcp021_odBoxOk 5
      ⟨6655, 6671, 1024, 42, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp021_od5_s1_6 :
    pcp021_odBoxOk 5
      ⟨6671, 6687, 1024, 42, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od5_s1_7 :
    pcp021_odBoxOk 5
      ⟨6687, 6703, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od5_s1_8 :
    pcp021_odBoxOk 5
      ⟨6703, 6719, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od5_s1_9 :
    pcp021_odBoxOk 5
      ⟨6719, 6735, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od5_s1_10 :
    pcp021_odBoxOk 5
      ⟨6735, 6751, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od5_s1_11 :
    pcp021_odBoxOk 5
      ⟨6751, 6767, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od5_s1_12 :
    pcp021_odBoxOk 5
      ⟨6767, 6783, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od5_s1_13 :
    pcp021_odBoxOk 5
      ⟨6783, 6799, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od5_s1_14 :
    pcp021_odBoxOk 5
      ⟨6799, 6815, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od5_s1_15 :
    pcp021_odBoxOk 5
      ⟨6815, 6831, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od5_s1_16 :
    pcp021_odBoxOk 5
      ⟨6831, 6847, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od5_s1_17 :
    pcp021_odBoxOk 5
      ⟨6847, 6863, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od5_s1_18 :
    pcp021_odBoxOk 5
      ⟨6863, 6879, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od5_s1_19 :
    pcp021_odBoxOk 5
      ⟨6879, 6895, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od5_s1_20 :
    pcp021_odBoxOk 5
      ⟨6895, 6911, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od5_s1_21 :
    pcp021_odBoxOk 5
      ⟨6911, 6927, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od5_s1_22 :
    pcp021_odBoxOk 5
      ⟨6927, 6943, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od5_s1_23 :
    pcp021_odBoxOk 5
      ⟨6943, 6959, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od5_s1_24 :
    pcp021_odBoxOk 5
      ⟨6959, 6975, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od5_s1_25 :
    pcp021_odBoxOk 5
      ⟨6975, 6991, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od5_s1_26 :
    pcp021_odBoxOk 5
      ⟨6991, 7007, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od5_s1_27 :
    pcp021_odBoxOk 5
      ⟨7007, 7023, 1024, 42, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od5_s1_28 :
    pcp021_odBoxOk 5
      ⟨7023, 7031, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od5_s1_29 :
    pcp021_odBoxOk 5
      ⟨7031, 7039, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od5_s1_30 :
    pcp021_odBoxOk 5
      ⟨7039, 7047, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od5_s1_31 :
    pcp021_odBoxOk 5
      ⟨7047, 7055, 1024, 42, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od5_s1_32 :
    pcp021_odBoxOk 5
      ⟨7055, 7063, 1024, 42, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od5_s1_33 :
    pcp021_odBoxOk 5
      ⟨7063, 7067, 1024, 48, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od5_s1_34 :
    pcp021_odBoxOk 5
      ⟨7067, 7071, 1024, 48, 16, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od5_s1_35 :
    pcp021_odBoxOk 5
      ⟨7071, 7073, 1024, 48, 18, 1, false⟩ = true := by
  decide +kernel
def pcp021_od5_s1_boxes : List OddFastBox :=
  [⟨6609, 6611, 1024, 48, 14, 1, true⟩, ⟨6611, 6615, 1024, 48, 14, 1, true⟩,
   ⟨6615, 6623, 1024, 42, 14, 1, true⟩, ⟨6623, 6639, 1024, 42, 16, 4, true⟩,
   ⟨6639, 6655, 1024, 42, 14, 1, true⟩, ⟨6655, 6671, 1024, 42, 13, 1, true⟩,
   ⟨6671, 6687, 1024, 42, 14, 1, false⟩, ⟨6687, 6703, 1024, 42, 13, 1, false⟩,
   ⟨6703, 6719, 1024, 42, 13, 1, false⟩, ⟨6719, 6735, 1024, 42, 13, 1, false⟩,
   ⟨6735, 6751, 1024, 42, 12, 1, false⟩, ⟨6751, 6767, 1024, 42, 12, 1, false⟩,
   ⟨6767, 6783, 1024, 42, 12, 1, false⟩, ⟨6783, 6799, 1024, 42, 12, 1, false⟩,
   ⟨6799, 6815, 1024, 42, 12, 1, false⟩, ⟨6815, 6831, 1024, 42, 12, 1, false⟩,
   ⟨6831, 6847, 1024, 42, 12, 1, false⟩, ⟨6847, 6863, 1024, 42, 12, 1, false⟩,
   ⟨6863, 6879, 1024, 42, 12, 1, false⟩, ⟨6879, 6895, 1024, 42, 12, 1, false⟩,
   ⟨6895, 6911, 1024, 42, 12, 1, false⟩, ⟨6911, 6927, 1024, 42, 12, 1, false⟩,
   ⟨6927, 6943, 1024, 42, 12, 1, false⟩, ⟨6943, 6959, 1024, 42, 12, 1, false⟩,
   ⟨6959, 6975, 1024, 42, 13, 1, false⟩, ⟨6975, 6991, 1024, 42, 13, 1, false⟩,
   ⟨6991, 7007, 1024, 42, 13, 1, false⟩, ⟨7007, 7023, 1024, 42, 14, 1, false⟩,
   ⟨7023, 7031, 1024, 42, 13, 1, false⟩, ⟨7031, 7039, 1024, 42, 13, 1, false⟩,
   ⟨7039, 7047, 1024, 42, 13, 1, false⟩, ⟨7047, 7055, 1024, 42, 14, 1, false⟩,
   ⟨7055, 7063, 1024, 42, 15, 1, false⟩, ⟨7063, 7067, 1024, 48, 14, 1, false⟩,
   ⟨7067, 7071, 1024, 48, 16, 1, false⟩, ⟨7071, 7073, 1024, 48, 18, 1, false⟩]
theorem pcp021_od5_s1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp021_pPos pcp021_pNeg pcp021_pPosCol pcp021_pNegCol
      1030 1034 2754 2759 2000 5 48 1 7073 1024 6609 1024 pcp021_od5_s1_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp021_od5_s1_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od5_s1_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od5_s1_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od5_s1_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od5_s1_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od5_s1_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od5_s1_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od5_s1_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od5_s1_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od5_s1_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od5_s1_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od5_s1_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od5_s1_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od5_s1_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od5_s1_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od5_s1_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od5_s1_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od5_s1_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od5_s1_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od5_s1_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od5_s1_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od5_s1_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od5_s1_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od5_s1_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od5_s1_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od5_s1_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od5_s1_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od5_s1_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od5_s1_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od5_s1_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od5_s1_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od5_s1_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od5_s1_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od5_s1_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od5_s1_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od5_s1_35 <|
  checkOddSegFast_nil (by decide)

theorem pcp021_od5_s1 :
    OnRect 1030 1034 2754 2759 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp021_alpha 48 1 5
        6609 1024 7073 1024) :=
  pcp021_oddSeg 5 6609 1024 (by decide) 7073 1024 (by decide)
    pcp021_od5_s1_boxes rfl pcp021_od5_s1_ok

theorem pcp021_od5_s2_0 :
    pcp021_odBoxOk 5
      ⟨7233, 7237, 1024, 47, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od5_s2_1 :
    pcp021_odBoxOk 5
      ⟨7237, 7245, 1024, 41, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od5_s2_2 :
    pcp021_odBoxOk 5
      ⟨7245, 7253, 1024, 41, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od5_s2_3 :
    pcp021_odBoxOk 5
      ⟨7253, 7261, 1024, 41, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od5_s2_4 :
    pcp021_odBoxOk 5
      ⟨7261, 7277, 1024, 41, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od5_s2_5 :
    pcp021_odBoxOk 5
      ⟨7277, 7293, 1024, 41, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od5_s2_6 :
    pcp021_odBoxOk 5
      ⟨7293, 7309, 1024, 41, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od5_s2_7 :
    pcp021_odBoxOk 5
      ⟨7309, 7325, 1024, 41, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od5_s2_8 :
    pcp021_odBoxOk 5
      ⟨7325, 7341, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od5_s2_9 :
    pcp021_odBoxOk 5
      ⟨7341, 7357, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od5_s2_10 :
    pcp021_odBoxOk 5
      ⟨7357, 7389, 1024, 41, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od5_s2_11 :
    pcp021_odBoxOk 5
      ⟨7389, 7421, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od5_s2_12 :
    pcp021_odBoxOk 5
      ⟨7421, 7453, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od5_s2_13 :
    pcp021_odBoxOk 5
      ⟨7453, 7485, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od5_s2_14 :
    pcp021_odBoxOk 5
      ⟨7485, 7517, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od5_s2_15 :
    pcp021_odBoxOk 5
      ⟨7517, 7549, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od5_s2_16 :
    pcp021_odBoxOk 5
      ⟨7549, 7581, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od5_s2_17 :
    pcp021_odBoxOk 5
      ⟨7581, 7613, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od5_s2_18 :
    pcp021_odBoxOk 5
      ⟨7613, 7677, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od5_s2_19 :
    pcp021_odBoxOk 5
      ⟨7677, 7741, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od5_s2_20 :
    pcp021_odBoxOk 5
      ⟨7741, 7805, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od5_s2_21 :
    pcp021_odBoxOk 5
      ⟨7805, 7869, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od5_s2_22 :
    pcp021_odBoxOk 5
      ⟨7869, 7933, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od5_s2_23 :
    pcp021_odBoxOk 5
      ⟨7933, 7997, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od5_s2_24 :
    pcp021_odBoxOk 5
      ⟨7997, 8061, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od5_s2_25 :
    pcp021_odBoxOk 5
      ⟨8061, 8125, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od5_s2_26 :
    pcp021_odBoxOk 5
      ⟨8125, 8189, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od5_s2_27 :
    pcp021_odBoxOk 5
      ⟨8189, 8317, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od5_s2_28 :
    pcp021_odBoxOk 5
      ⟨8317, 8445, 1024, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od5_s2_29 :
    pcp021_odBoxOk 5
      ⟨8445, 8573, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od5_s2_30 :
    pcp021_odBoxOk 5
      ⟨8573, 8701, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od5_s2_31 :
    pcp021_odBoxOk 5
      ⟨8701, 8829, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od5_s2_32 :
    pcp021_odBoxOk 5
      ⟨8829, 8957, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od5_s2_33 :
    pcp021_odBoxOk 5
      ⟨8957, 9085, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od5_s2_34 :
    pcp021_odBoxOk 5
      ⟨9085, 9213, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od5_s2_35 :
    pcp021_odBoxOk 5
      ⟨9213, 9341, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od5_s2_36 :
    pcp021_odBoxOk 5
      ⟨9341, 9469, 1024, 39, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od5_s2_37 :
    pcp021_odBoxOk 5
      ⟨9469, 9597, 1024, 39, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od5_s2_38 :
    pcp021_odBoxOk 5
      ⟨9597, 9725, 1024, 39, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od5_s2_39 :
    pcp021_odBoxOk 5
      ⟨9725, 9981, 1024, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od5_s2_40 :
    pcp021_odBoxOk 5
      ⟨9981, 10237, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od5_s2_41 :
    pcp021_odBoxOk 5
      ⟨10237, 10493, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od5_s2_42 :
    pcp021_odBoxOk 5
      ⟨10493, 10749, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od5_s2_43 :
    pcp021_odBoxOk 5
      ⟨10749, 11005, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od5_s2_44 :
    pcp021_odBoxOk 5
      ⟨11005, 11261, 1024, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od5_s2_45 :
    pcp021_odBoxOk 5
      ⟨11261, 11517, 1024, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od5_s2_46 :
    pcp021_odBoxOk 5
      ⟨11517, 11773, 1024, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od5_s2_47 :
    pcp021_odBoxOk 5
      ⟨11773, 12029, 1024, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od5_s2_48 :
    pcp021_odBoxOk 5
      ⟨12029, 12285, 1024, 37, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od5_s2_49 :
    pcp021_odBoxOk 5
      ⟨12285, 12541, 1024, 37, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od5_s2_50 :
    pcp021_odBoxOk 5
      ⟨12541, 12797, 1024, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od5_s2_51 :
    pcp021_odBoxOk 5
      ⟨12797, 13053, 1024, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od5_s2_52 :
    pcp021_odBoxOk 5
      ⟨13053, 13309, 1024, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od5_s2_53 :
    pcp021_odBoxOk 5
      ⟨13309, 13565, 1024, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od5_s2_54 :
    pcp021_odBoxOk 5
      ⟨13565, 13821, 1024, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od5_s2_55 :
    pcp021_odBoxOk 5
      ⟨13821, 14077, 1024, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od5_s2_56 :
    pcp021_odBoxOk 5
      ⟨14077, 14333, 1024, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od5_s2_57 :
    pcp021_odBoxOk 5
      ⟨14333, 14589, 1024, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od5_s2_58 :
    pcp021_odBoxOk 5
      ⟨14589, 14845, 1024, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od5_s2_59 :
    pcp021_odBoxOk 5
      ⟨14845, 15101, 1024, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od5_s2_60 :
    pcp021_odBoxOk 5
      ⟨15101, 15613, 1024, 34, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od5_s2_61 :
    pcp021_odBoxOk 5
      ⟨15613, 16125, 1024, 33, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od5_s2_62 :
    pcp021_odBoxOk 5
      ⟨16125, 16637, 1024, 33, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od5_s2_63 :
    pcp021_odBoxOk 5
      ⟨16637, 17149, 1024, 32, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od5_s2_64 :
    pcp021_odBoxOk 5
      ⟨17149, 17661, 1024, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od5_s2_65 :
    pcp021_odBoxOk 5
      ⟨17661, 18173, 1024, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od5_s2_66 :
    pcp021_odBoxOk 5
      ⟨18173, 18685, 1024, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od5_s2_67 :
    pcp021_odBoxOk 5
      ⟨18685, 19197, 1024, 30, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od5_s2_68 :
    pcp021_odBoxOk 5
      ⟨19197, 19709, 1024, 30, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp021_od5_s2_69 :
    pcp021_odBoxOk 5
      ⟨19709, 20221, 1024, 29, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp021_od5_s2_70 :
    pcp021_odBoxOk 5
      ⟨20221, 20733, 1024, 29, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp021_od5_s2_71 :
    pcp021_odBoxOk 5
      ⟨20733, 21245, 1024, 28, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp021_od5_s2_72 :
    pcp021_odBoxOk 5
      ⟨21245, 21757, 1024, 28, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp021_od5_s2_73 :
    pcp021_odBoxOk 5
      ⟨21757, 22269, 1024, 27, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp021_od5_s2_74 :
    pcp021_odBoxOk 5
      ⟨22269, 22781, 1024, 27, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp021_od5_s2_75 :
    pcp021_odBoxOk 5
      ⟨22781, 23293, 1024, 26, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp021_od5_s2_76 :
    pcp021_odBoxOk 5
      ⟨23293, 24317, 1024, 26, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od5_s2_77 :
    pcp021_odBoxOk 5
      ⟨24317, 25341, 1024, 25, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od5_s2_78 :
    pcp021_odBoxOk 5
      ⟨25341, 26365, 1024, 24, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp021_od5_s2_79 :
    pcp021_odBoxOk 5
      ⟨26365, 27389, 1024, 23, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp021_od5_s2_80 :
    pcp021_odBoxOk 5
      ⟨27389, 28413, 1024, 22, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp021_od5_s2_81 :
    pcp021_odBoxOk 5
      ⟨28413, 29437, 1024, 21, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp021_od5_s2_82 :
    pcp021_odBoxOk 5
      ⟨29437, 30461, 1024, 20, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp021_od5_s2_83 :
    pcp021_odBoxOk 5
      ⟨30461, 31485, 1024, 19, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp021_od5_s2_84 :
    pcp021_odBoxOk 5
      ⟨31485, 32509, 1024, 18, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp021_od5_s2_85 :
    pcp021_odBoxOk 5
      ⟨32509, 33533, 1024, 17, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp021_od5_s2_86 :
    pcp021_odBoxOk 5
      ⟨33533, 34557, 1024, 16, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp021_od5_s2_87 :
    pcp021_odBoxOk 5
      ⟨34557, 35581, 1024, 15, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp021_od5_s2_88 :
    pcp021_odBoxOk 5
      ⟨35581, 36605, 1024, 14, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp021_od5_s2_89 :
    pcp021_odBoxOk 5
      ⟨36605, 38653, 1024, 13, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp021_od5_s2_90 :
    pcp021_odBoxOk 5
      ⟨38653, 40701, 1024, 11, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp021_od5_s2_91 :
    pcp021_odBoxOk 5
      ⟨40701, 42749, 1024, 9, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp021_od5_s2_92 :
    pcp021_odBoxOk 5
      ⟨42749, 44797, 1024, 7, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp021_od5_s2_93 :
    pcp021_odBoxOk 5
      ⟨44797, 46845, 1024, 5, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp021_od5_s2_94 :
    pcp021_odBoxOk 5
      ⟨46845, 49152, 1024, 3, 3, 0, false⟩ = true := by
  decide +kernel
def pcp021_od5_s2_boxes_c0 : List OddFastBox :=
  [⟨7233, 7237, 1024, 47, 15, 1, false⟩, ⟨7237, 7245, 1024, 41, 15, 1, false⟩,
   ⟨7245, 7253, 1024, 41, 13, 1, false⟩, ⟨7253, 7261, 1024, 41, 13, 1, false⟩,
   ⟨7261, 7277, 1024, 41, 14, 1, false⟩, ⟨7277, 7293, 1024, 41, 13, 1, false⟩,
   ⟨7293, 7309, 1024, 41, 12, 1, false⟩, ⟨7309, 7325, 1024, 41, 12, 1, false⟩,
   ⟨7325, 7341, 1024, 41, 11, 1, false⟩, ⟨7341, 7357, 1024, 41, 11, 1, false⟩,
   ⟨7357, 7389, 1024, 41, 13, 1, false⟩, ⟨7389, 7421, 1024, 41, 11, 1, false⟩,
   ⟨7421, 7453, 1024, 41, 11, 1, false⟩, ⟨7453, 7485, 1024, 41, 10, 1, false⟩,
   ⟨7485, 7517, 1024, 41, 10, 1, false⟩, ⟨7517, 7549, 1024, 41, 10, 1, false⟩,
   ⟨7549, 7581, 1024, 41, 9, 1, false⟩, ⟨7581, 7613, 1024, 41, 9, 1, false⟩,
   ⟨7613, 7677, 1024, 41, 11, 1, false⟩, ⟨7677, 7741, 1024, 41, 10, 1, false⟩,
   ⟨7741, 7805, 1024, 41, 9, 1, false⟩, ⟨7805, 7869, 1024, 41, 9, 1, false⟩,
   ⟨7869, 7933, 1024, 41, 9, 1, false⟩, ⟨7933, 7997, 1024, 41, 8, 1, false⟩,
   ⟨7997, 8061, 1024, 41, 8, 1, false⟩, ⟨8061, 8125, 1024, 41, 8, 1, false⟩,
   ⟨8125, 8189, 1024, 41, 8, 1, false⟩, ⟨8189, 8317, 1024, 41, 10, 1, false⟩,
   ⟨8317, 8445, 1024, 40, 9, 1, false⟩, ⟨8445, 8573, 1024, 40, 8, 1, false⟩,
   ⟨8573, 8701, 1024, 40, 8, 1, false⟩, ⟨8701, 8829, 1024, 40, 7, 1, false⟩,
   ⟨8829, 8957, 1024, 40, 7, 1, false⟩, ⟨8957, 9085, 1024, 40, 7, 1, false⟩,
   ⟨9085, 9213, 1024, 40, 7, 1, false⟩, ⟨9213, 9341, 1024, 40, 7, 1, false⟩,
   ⟨9341, 9469, 1024, 39, 6, 1, false⟩, ⟨9469, 9597, 1024, 39, 6, 1, false⟩,
   ⟨9597, 9725, 1024, 39, 6, 1, false⟩, ⟨9725, 9981, 1024, 39, 9, 1, false⟩,
   ⟨9981, 10237, 1024, 39, 7, 1, false⟩, ⟨10237, 10493, 1024, 39, 7, 1, false⟩,
   ⟨10493, 10749, 1024, 38, 7, 1, false⟩, ⟨10749, 11005, 1024, 38, 7, 1, false⟩,
   ⟨11005, 11261, 1024, 38, 6, 1, false⟩, ⟨11261, 11517, 1024, 38, 6, 1, false⟩,
   ⟨11517, 11773, 1024, 37, 6, 1, false⟩, ⟨11773, 12029, 1024, 37, 6, 1, false⟩,
   ⟨12029, 12285, 1024, 37, 5, 1, false⟩, ⟨12285, 12541, 1024, 37, 5, 1, false⟩,
   ⟨12541, 12797, 1024, 36, 5, 1, false⟩, ⟨12797, 13053, 1024, 36, 5, 1, false⟩,
   ⟨13053, 13309, 1024, 36, 5, 1, false⟩, ⟨13309, 13565, 1024, 36, 5, 1, false⟩,
   ⟨13565, 13821, 1024, 35, 5, 1, false⟩, ⟨13821, 14077, 1024, 35, 5, 1, false⟩,
   ⟨14077, 14333, 1024, 35, 5, 1, false⟩, ⟨14333, 14589, 1024, 35, 5, 1, false⟩,
   ⟨14589, 14845, 1024, 34, 5, 1, false⟩, ⟨14845, 15101, 1024, 34, 5, 1, false⟩]
def pcp021_od5_s2_boxes_c1 : List OddFastBox :=
  [⟨15101, 15613, 1024, 34, 9, 1, false⟩, ⟨15613, 16125, 1024, 33, 7, 1, false⟩,
   ⟨16125, 16637, 1024, 33, 6, 1, false⟩, ⟨16637, 17149, 1024, 32, 6, 1, false⟩,
   ⟨17149, 17661, 1024, 32, 5, 1, false⟩, ⟨17661, 18173, 1024, 31, 5, 1, false⟩,
   ⟨18173, 18685, 1024, 31, 5, 1, false⟩, ⟨18685, 19197, 1024, 30, 5, 1, false⟩,
   ⟨19197, 19709, 1024, 30, 6, 0, false⟩, ⟨19709, 20221, 1024, 29, 5, 0, false⟩,
   ⟨20221, 20733, 1024, 29, 5, 0, false⟩, ⟨20733, 21245, 1024, 28, 5, 0, false⟩,
   ⟨21245, 21757, 1024, 28, 5, 0, false⟩, ⟨21757, 22269, 1024, 27, 5, 0, false⟩,
   ⟨22269, 22781, 1024, 27, 5, 0, false⟩, ⟨22781, 23293, 1024, 26, 4, 0, false⟩,
   ⟨23293, 24317, 1024, 26, 8, 1, false⟩, ⟨24317, 25341, 1024, 25, 6, 1, false⟩,
   ⟨25341, 26365, 1024, 24, 6, 0, false⟩, ⟨26365, 27389, 1024, 23, 5, 0, false⟩,
   ⟨27389, 28413, 1024, 22, 5, 0, false⟩, ⟨28413, 29437, 1024, 21, 5, 0, false⟩,
   ⟨29437, 30461, 1024, 20, 5, 0, false⟩, ⟨30461, 31485, 1024, 19, 4, 0, false⟩,
   ⟨31485, 32509, 1024, 18, 4, 0, false⟩, ⟨32509, 33533, 1024, 17, 4, 0, false⟩,
   ⟨33533, 34557, 1024, 16, 4, 0, false⟩, ⟨34557, 35581, 1024, 15, 4, 0, false⟩,
   ⟨35581, 36605, 1024, 14, 4, 0, false⟩, ⟨36605, 38653, 1024, 13, 7, 0, false⟩,
   ⟨38653, 40701, 1024, 11, 5, 0, false⟩, ⟨40701, 42749, 1024, 9, 5, 0, false⟩,
   ⟨42749, 44797, 1024, 7, 5, 0, false⟩, ⟨44797, 46845, 1024, 5, 4, 0, false⟩,
   ⟨46845, 49152, 1024, 3, 3, 0, false⟩]
def pcp021_od5_s2_boxes : List OddFastBox :=
  pcp021_od5_s2_boxes_c0 ++ pcp021_od5_s2_boxes_c1
private theorem pcp021_od5_s2_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp021_pPos pcp021_pNeg pcp021_pPosCol pcp021_pNegCol
      1030 1034 2754 2759 2000 5 48 1 49152 1024
      15101 1024 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp021_pPos pcp021_pNeg pcp021_pPosCol pcp021_pNegCol
      1030 1034 2754 2759 2000 5 48 1 49152 1024
      7233 1024 (pcp021_od5_s2_boxes_c0 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp021_od5_s2_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od5_s2_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od5_s2_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od5_s2_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od5_s2_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od5_s2_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od5_s2_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od5_s2_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od5_s2_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od5_s2_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od5_s2_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od5_s2_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od5_s2_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od5_s2_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od5_s2_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od5_s2_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od5_s2_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od5_s2_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od5_s2_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od5_s2_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od5_s2_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od5_s2_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od5_s2_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od5_s2_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od5_s2_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od5_s2_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od5_s2_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od5_s2_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od5_s2_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od5_s2_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od5_s2_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od5_s2_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od5_s2_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od5_s2_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od5_s2_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od5_s2_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od5_s2_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od5_s2_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od5_s2_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od5_s2_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od5_s2_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od5_s2_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od5_s2_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od5_s2_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od5_s2_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od5_s2_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od5_s2_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od5_s2_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od5_s2_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od5_s2_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od5_s2_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od5_s2_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od5_s2_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od5_s2_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od5_s2_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od5_s2_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od5_s2_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od5_s2_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od5_s2_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od5_s2_59 <|
  hr
private theorem pcp021_od5_s2_ok_last :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp021_pPos pcp021_pNeg pcp021_pPosCol pcp021_pNegCol
      1030 1034 2754 2759 2000 5 48 1 49152 1024
      15101 1024 pcp021_od5_s2_boxes_c1 = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp021_od5_s2_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od5_s2_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od5_s2_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od5_s2_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od5_s2_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od5_s2_65 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od5_s2_66 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od5_s2_67 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od5_s2_68 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od5_s2_69 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od5_s2_70 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od5_s2_71 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od5_s2_72 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od5_s2_73 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od5_s2_74 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od5_s2_75 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od5_s2_76 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od5_s2_77 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od5_s2_78 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od5_s2_79 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od5_s2_80 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od5_s2_81 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od5_s2_82 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od5_s2_83 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od5_s2_84 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od5_s2_85 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od5_s2_86 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od5_s2_87 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od5_s2_88 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od5_s2_89 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od5_s2_90 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od5_s2_91 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od5_s2_92 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od5_s2_93 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od5_s2_94 <|
  checkOddSegFast_nil (by decide)
theorem pcp021_od5_s2_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp021_pPos pcp021_pNeg pcp021_pPosCol pcp021_pNegCol
      1030 1034 2754 2759 2000 5 48 1 49152 1024
      7233 1024 pcp021_od5_s2_boxes = true :=
  pcp021_od5_s2_ok_s0 <|
  pcp021_od5_s2_ok_last

theorem pcp021_od5_s2 :
    OnRect 1030 1034 2754 2759 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp021_alpha 48 1 5
        7233 1024 49152 1024) :=
  pcp021_oddSeg 5 7233 1024 (by decide) 49152 1024 (by decide)
    pcp021_od5_s2_boxes rfl pcp021_od5_s2_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
