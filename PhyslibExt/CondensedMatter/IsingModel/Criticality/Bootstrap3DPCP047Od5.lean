/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP047Core

/-!
# Parent Odd Continuum Chunk 5 for `[517/1000,324/625]x[5553/4000,2783/2000]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp047_od5_s0_0 :
    pcp047_odBoxOk 5
      ⟨96, 97, 16, 42, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp047_od5_s0_1 :
    pcp047_odBoxOk 5
      ⟨97, 98, 16, 42, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp047_od5_s0_2 :
    pcp047_odBoxOk 5
      ⟨196, 197, 32, 42, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp047_od5_s0_3 :
    pcp047_odBoxOk 5
      ⟨197, 198, 32, 42, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp047_od5_s0_4 :
    pcp047_odBoxOk 5
      ⟨198, 199, 32, 42, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp047_od5_s0_5 :
    pcp047_odBoxOk 5
      ⟨199, 200, 32, 42, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp047_od5_s0_6 :
    pcp047_odBoxOk 5
      ⟨200, 201, 32, 42, 14, 1, true⟩ = true := by
  decide +kernel
theorem pcp047_od5_s0_7 :
    pcp047_odBoxOk 5
      ⟨402, 403, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp047_od5_s0_8 :
    pcp047_odBoxOk 5
      ⟨403, 404, 64, 42, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp047_od5_s0_9 :
    pcp047_odBoxOk 5
      ⟨404, 405, 64, 42, 14, 1, true⟩ = true := by
  decide +kernel
theorem pcp047_od5_s0_10 :
    pcp047_odBoxOk 5
      ⟨810, 811, 128, 42, 14, 1, true⟩ = true := by
  decide +kernel
theorem pcp047_od5_s0_11 :
    pcp047_odBoxOk 5
      ⟨811, 812, 128, 42, 18, 1, true⟩ = true := by
  decide +kernel
theorem pcp047_od5_s0_12 :
    pcp047_odBoxOk 5
      ⟨1624, 1625, 256, 48, 14, 4, true⟩ = true := by
  decide +kernel
theorem pcp047_od5_s0_13 :
    pcp047_odBoxOk 5
      ⟨3250, 3251, 512, 48, 15, 4, true⟩ = true := by
  decide +kernel
theorem pcp047_od5_s0_14 :
    pcp047_odBoxOk 5
      ⟨6502, 6503, 1024, 48, 16, 4, true⟩ = true := by
  decide +kernel
def pcp047_od5_s0_boxes : List OddFastBox :=
  [⟨96, 97, 16, 42, 10, 1, true⟩, ⟨97, 98, 16, 42, 11, 1, true⟩, ⟨196, 197, 32, 42, 10, 1, true⟩,
   ⟨197, 198, 32, 42, 10, 1, true⟩, ⟨198, 199, 32, 42, 11, 1, true⟩,
   ⟨199, 200, 32, 42, 12, 1, true⟩, ⟨200, 201, 32, 42, 14, 1, true⟩,
   ⟨402, 403, 64, 42, 12, 1, true⟩, ⟨403, 404, 64, 42, 13, 1, true⟩,
   ⟨404, 405, 64, 42, 14, 1, true⟩, ⟨810, 811, 128, 42, 14, 1, true⟩,
   ⟨811, 812, 128, 42, 18, 1, true⟩, ⟨1624, 1625, 256, 48, 14, 4, true⟩,
   ⟨3250, 3251, 512, 48, 15, 4, true⟩, ⟨6502, 6503, 1024, 48, 16, 4, true⟩]
theorem pcp047_od5_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp047_pPos pcp047_pNeg pcp047_pPosCol pcp047_pNegCol
      10340 10368 27765 27830 20000 5 48 1 6503 1024 96 16 pcp047_od5_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp047_od5_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od5_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od5_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od5_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od5_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od5_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od5_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od5_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od5_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od5_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od5_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od5_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od5_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od5_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od5_s0_14 <|
  checkOddSegFast_nil (by decide)

theorem pcp047_od5_s0 :
    OnRect 10340 10368 27765 27830 20000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp047_alpha 48 1 5
        96 16 6503 1024) :=
  pcp047_oddSeg 5 96 16 (by decide) 6503 1024 (by decide)
    pcp047_od5_s0_boxes rfl pcp047_od5_s0_ok

theorem pcp047_od5_s1_0 :
    pcp047_odBoxOk 5
      ⟨6631, 6633, 1024, 48, 16, 1, true⟩ = true := by
  decide +kernel
theorem pcp047_od5_s1_1 :
    pcp047_odBoxOk 5
      ⟨6633, 6637, 1024, 48, 15, 1, true⟩ = true := by
  decide +kernel
theorem pcp047_od5_s1_2 :
    pcp047_odBoxOk 5
      ⟨6637, 6645, 1024, 42, 15, 1, true⟩ = true := by
  decide +kernel
theorem pcp047_od5_s1_3 :
    pcp047_odBoxOk 5
      ⟨6645, 6653, 1024, 42, 14, 1, true⟩ = true := by
  decide +kernel
theorem pcp047_od5_s1_4 :
    pcp047_odBoxOk 5
      ⟨6653, 6669, 1024, 42, 15, 5, true⟩ = true := by
  decide +kernel
theorem pcp047_od5_s1_5 :
    pcp047_odBoxOk 5
      ⟨6669, 6677, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od5_s1_6 :
    pcp047_odBoxOk 5
      ⟨6677, 6685, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od5_s1_7 :
    pcp047_odBoxOk 5
      ⟨6685, 6693, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od5_s1_8 :
    pcp047_odBoxOk 5
      ⟨6693, 6709, 1024, 42, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od5_s1_9 :
    pcp047_odBoxOk 5
      ⟨6709, 6725, 1024, 42, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od5_s1_10 :
    pcp047_odBoxOk 5
      ⟨6725, 6741, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od5_s1_11 :
    pcp047_odBoxOk 5
      ⟨6741, 6757, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od5_s1_12 :
    pcp047_odBoxOk 5
      ⟨6757, 6773, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od5_s1_13 :
    pcp047_odBoxOk 5
      ⟨6773, 6789, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od5_s1_14 :
    pcp047_odBoxOk 5
      ⟨6789, 6805, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od5_s1_15 :
    pcp047_odBoxOk 5
      ⟨6805, 6821, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od5_s1_16 :
    pcp047_odBoxOk 5
      ⟨6821, 6837, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od5_s1_17 :
    pcp047_odBoxOk 5
      ⟨6837, 6853, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od5_s1_18 :
    pcp047_odBoxOk 5
      ⟨6853, 6869, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od5_s1_19 :
    pcp047_odBoxOk 5
      ⟨6869, 6885, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od5_s1_20 :
    pcp047_odBoxOk 5
      ⟨6885, 6901, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od5_s1_21 :
    pcp047_odBoxOk 5
      ⟨6901, 6917, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od5_s1_22 :
    pcp047_odBoxOk 5
      ⟨6917, 6933, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od5_s1_23 :
    pcp047_odBoxOk 5
      ⟨6933, 6949, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od5_s1_24 :
    pcp047_odBoxOk 5
      ⟨6949, 6965, 1024, 42, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od5_s1_25 :
    pcp047_odBoxOk 5
      ⟨6965, 6973, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od5_s1_26 :
    pcp047_odBoxOk 5
      ⟨6973, 6981, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od5_s1_27 :
    pcp047_odBoxOk 5
      ⟨6981, 6989, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od5_s1_28 :
    pcp047_odBoxOk 5
      ⟨6989, 6997, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od5_s1_29 :
    pcp047_odBoxOk 5
      ⟨6997, 7005, 1024, 42, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od5_s1_30 :
    pcp047_odBoxOk 5
      ⟨7005, 7013, 1024, 42, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od5_s1_31 :
    pcp047_odBoxOk 5
      ⟨7013, 7017, 1024, 48, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od5_s1_32 :
    pcp047_odBoxOk 5
      ⟨7017, 7021, 1024, 48, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od5_s1_33 :
    pcp047_odBoxOk 5
      ⟨7021, 7023, 1024, 48, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od5_s1_34 :
    pcp047_odBoxOk 5
      ⟨7023, 7025, 1024, 48, 17, 1, false⟩ = true := by
  decide +kernel
def pcp047_od5_s1_boxes : List OddFastBox :=
  [⟨6631, 6633, 1024, 48, 16, 1, true⟩, ⟨6633, 6637, 1024, 48, 15, 1, true⟩,
   ⟨6637, 6645, 1024, 42, 15, 1, true⟩, ⟨6645, 6653, 1024, 42, 14, 1, true⟩,
   ⟨6653, 6669, 1024, 42, 15, 5, true⟩, ⟨6669, 6677, 1024, 42, 13, 1, false⟩,
   ⟨6677, 6685, 1024, 42, 13, 1, false⟩, ⟨6685, 6693, 1024, 42, 12, 1, false⟩,
   ⟨6693, 6709, 1024, 42, 14, 1, false⟩, ⟨6709, 6725, 1024, 42, 14, 1, false⟩,
   ⟨6725, 6741, 1024, 42, 13, 1, false⟩, ⟨6741, 6757, 1024, 42, 13, 1, false⟩,
   ⟨6757, 6773, 1024, 42, 12, 1, false⟩, ⟨6773, 6789, 1024, 42, 12, 1, false⟩,
   ⟨6789, 6805, 1024, 42, 12, 1, false⟩, ⟨6805, 6821, 1024, 42, 12, 1, false⟩,
   ⟨6821, 6837, 1024, 42, 12, 1, false⟩, ⟨6837, 6853, 1024, 42, 12, 1, false⟩,
   ⟨6853, 6869, 1024, 42, 12, 1, false⟩, ⟨6869, 6885, 1024, 42, 12, 1, false⟩,
   ⟨6885, 6901, 1024, 42, 12, 1, false⟩, ⟨6901, 6917, 1024, 42, 13, 1, false⟩,
   ⟨6917, 6933, 1024, 42, 13, 1, false⟩, ⟨6933, 6949, 1024, 42, 13, 1, false⟩,
   ⟨6949, 6965, 1024, 42, 14, 1, false⟩, ⟨6965, 6973, 1024, 42, 12, 1, false⟩,
   ⟨6973, 6981, 1024, 42, 13, 1, false⟩, ⟨6981, 6989, 1024, 42, 13, 1, false⟩,
   ⟨6989, 6997, 1024, 42, 13, 1, false⟩, ⟨6997, 7005, 1024, 42, 14, 1, false⟩,
   ⟨7005, 7013, 1024, 42, 14, 1, false⟩, ⟨7013, 7017, 1024, 48, 14, 1, false⟩,
   ⟨7017, 7021, 1024, 48, 14, 1, false⟩, ⟨7021, 7023, 1024, 48, 15, 1, false⟩,
   ⟨7023, 7025, 1024, 48, 17, 1, false⟩]
theorem pcp047_od5_s1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp047_pPos pcp047_pNeg pcp047_pPosCol pcp047_pNegCol
      10340 10368 27765 27830 20000 5 48 1 7025 1024 6631 1024 pcp047_od5_s1_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp047_od5_s1_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od5_s1_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od5_s1_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od5_s1_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od5_s1_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od5_s1_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od5_s1_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od5_s1_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od5_s1_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od5_s1_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od5_s1_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od5_s1_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od5_s1_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od5_s1_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od5_s1_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od5_s1_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od5_s1_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od5_s1_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od5_s1_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od5_s1_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od5_s1_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od5_s1_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od5_s1_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od5_s1_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od5_s1_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od5_s1_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od5_s1_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od5_s1_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od5_s1_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od5_s1_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od5_s1_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od5_s1_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od5_s1_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od5_s1_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od5_s1_34 <|
  checkOddSegFast_nil (by decide)

theorem pcp047_od5_s1 :
    OnRect 10340 10368 27765 27830 20000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp047_alpha 48 1 5
        6631 1024 7025 1024) :=
  pcp047_oddSeg 5 6631 1024 (by decide) 7025 1024 (by decide)
    pcp047_od5_s1_boxes rfl pcp047_od5_s1_ok

theorem pcp047_od5_s2_0 :
    pcp047_odBoxOk 5
      ⟨7217, 7221, 1024, 47, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od5_s2_1 :
    pcp047_odBoxOk 5
      ⟨7221, 7229, 1024, 41, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od5_s2_2 :
    pcp047_odBoxOk 5
      ⟨7229, 7237, 1024, 41, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od5_s2_3 :
    pcp047_odBoxOk 5
      ⟨7237, 7253, 1024, 41, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od5_s2_4 :
    pcp047_odBoxOk 5
      ⟨7253, 7269, 1024, 41, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od5_s2_5 :
    pcp047_odBoxOk 5
      ⟨7269, 7285, 1024, 41, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od5_s2_6 :
    pcp047_odBoxOk 5
      ⟨7285, 7301, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od5_s2_7 :
    pcp047_odBoxOk 5
      ⟨7301, 7317, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od5_s2_8 :
    pcp047_odBoxOk 5
      ⟨7317, 7349, 1024, 41, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od5_s2_9 :
    pcp047_odBoxOk 5
      ⟨7349, 7381, 1024, 41, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od5_s2_10 :
    pcp047_odBoxOk 5
      ⟨7381, 7413, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od5_s2_11 :
    pcp047_odBoxOk 5
      ⟨7413, 7445, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od5_s2_12 :
    pcp047_odBoxOk 5
      ⟨7445, 7477, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od5_s2_13 :
    pcp047_odBoxOk 5
      ⟨7477, 7509, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od5_s2_14 :
    pcp047_odBoxOk 5
      ⟨7509, 7541, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od5_s2_15 :
    pcp047_odBoxOk 5
      ⟨7541, 7605, 1024, 41, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od5_s2_16 :
    pcp047_odBoxOk 5
      ⟨7605, 7669, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od5_s2_17 :
    pcp047_odBoxOk 5
      ⟨7669, 7733, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od5_s2_18 :
    pcp047_odBoxOk 5
      ⟨7733, 7797, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od5_s2_19 :
    pcp047_odBoxOk 5
      ⟨7797, 7861, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od5_s2_20 :
    pcp047_odBoxOk 5
      ⟨7861, 7925, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od5_s2_21 :
    pcp047_odBoxOk 5
      ⟨7925, 7989, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od5_s2_22 :
    pcp047_odBoxOk 5
      ⟨7989, 8053, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od5_s2_23 :
    pcp047_odBoxOk 5
      ⟨8053, 8181, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od5_s2_24 :
    pcp047_odBoxOk 5
      ⟨8181, 8309, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od5_s2_25 :
    pcp047_odBoxOk 5
      ⟨8309, 8437, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od5_s2_26 :
    pcp047_odBoxOk 5
      ⟨8437, 8565, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od5_s2_27 :
    pcp047_odBoxOk 5
      ⟨8565, 8693, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od5_s2_28 :
    pcp047_odBoxOk 5
      ⟨8693, 8821, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od5_s2_29 :
    pcp047_odBoxOk 5
      ⟨8821, 8949, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od5_s2_30 :
    pcp047_odBoxOk 5
      ⟨8949, 9077, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od5_s2_31 :
    pcp047_odBoxOk 5
      ⟨9077, 9205, 1024, 40, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od5_s2_32 :
    pcp047_odBoxOk 5
      ⟨9205, 9333, 1024, 40, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od5_s2_33 :
    pcp047_odBoxOk 5
      ⟨9333, 9589, 1024, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od5_s2_34 :
    pcp047_odBoxOk 5
      ⟨9589, 9845, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od5_s2_35 :
    pcp047_odBoxOk 5
      ⟨9845, 10101, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od5_s2_36 :
    pcp047_odBoxOk 5
      ⟨10101, 10357, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od5_s2_37 :
    pcp047_odBoxOk 5
      ⟨10357, 10613, 1024, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od5_s2_38 :
    pcp047_odBoxOk 5
      ⟨10613, 10869, 1024, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od5_s2_39 :
    pcp047_odBoxOk 5
      ⟨10869, 11125, 1024, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od5_s2_40 :
    pcp047_odBoxOk 5
      ⟨11125, 11381, 1024, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od5_s2_41 :
    pcp047_odBoxOk 5
      ⟨11381, 11637, 1024, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od5_s2_42 :
    pcp047_odBoxOk 5
      ⟨11637, 11893, 1024, 37, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od5_s2_43 :
    pcp047_odBoxOk 5
      ⟨11893, 12149, 1024, 37, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od5_s2_44 :
    pcp047_odBoxOk 5
      ⟨12149, 12405, 1024, 37, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od5_s2_45 :
    pcp047_odBoxOk 5
      ⟨12405, 12661, 1024, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od5_s2_46 :
    pcp047_odBoxOk 5
      ⟨12661, 12917, 1024, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od5_s2_47 :
    pcp047_odBoxOk 5
      ⟨12917, 13173, 1024, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od5_s2_48 :
    pcp047_odBoxOk 5
      ⟨13173, 13685, 1024, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od5_s2_49 :
    pcp047_odBoxOk 5
      ⟨13685, 14197, 1024, 35, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od5_s2_50 :
    pcp047_odBoxOk 5
      ⟨14197, 14709, 1024, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od5_s2_51 :
    pcp047_odBoxOk 5
      ⟨14709, 15221, 1024, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od5_s2_52 :
    pcp047_odBoxOk 5
      ⟨15221, 15733, 1024, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od5_s2_53 :
    pcp047_odBoxOk 5
      ⟨15733, 16245, 1024, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od5_s2_54 :
    pcp047_odBoxOk 5
      ⟨16245, 16757, 1024, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od5_s2_55 :
    pcp047_odBoxOk 5
      ⟨16757, 17269, 1024, 32, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp047_od5_s2_56 :
    pcp047_odBoxOk 5
      ⟨17269, 17781, 1024, 32, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp047_od5_s2_57 :
    pcp047_odBoxOk 5
      ⟨17781, 18293, 1024, 31, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp047_od5_s2_58 :
    pcp047_odBoxOk 5
      ⟨18293, 18805, 1024, 31, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp047_od5_s2_59 :
    pcp047_odBoxOk 5
      ⟨18805, 19317, 1024, 30, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp047_od5_s2_60 :
    pcp047_odBoxOk 5
      ⟨19317, 19829, 1024, 30, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp047_od5_s2_61 :
    pcp047_odBoxOk 5
      ⟨19829, 20341, 1024, 29, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp047_od5_s2_62 :
    pcp047_odBoxOk 5
      ⟨20341, 21365, 1024, 29, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od5_s2_63 :
    pcp047_odBoxOk 5
      ⟨21365, 22389, 1024, 28, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp047_od5_s2_64 :
    pcp047_odBoxOk 5
      ⟨22389, 23413, 1024, 27, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp047_od5_s2_65 :
    pcp047_odBoxOk 5
      ⟨23413, 24437, 1024, 26, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp047_od5_s2_66 :
    pcp047_odBoxOk 5
      ⟨24437, 25461, 1024, 25, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp047_od5_s2_67 :
    pcp047_odBoxOk 5
      ⟨25461, 26485, 1024, 24, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp047_od5_s2_68 :
    pcp047_odBoxOk 5
      ⟨26485, 27509, 1024, 23, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp047_od5_s2_69 :
    pcp047_odBoxOk 5
      ⟨27509, 28533, 1024, 22, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp047_od5_s2_70 :
    pcp047_odBoxOk 5
      ⟨28533, 29557, 1024, 21, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp047_od5_s2_71 :
    pcp047_odBoxOk 5
      ⟨29557, 30581, 1024, 20, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp047_od5_s2_72 :
    pcp047_odBoxOk 5
      ⟨30581, 32629, 1024, 19, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp047_od5_s2_73 :
    pcp047_odBoxOk 5
      ⟨32629, 34677, 1024, 17, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp047_od5_s2_74 :
    pcp047_odBoxOk 5
      ⟨34677, 36725, 1024, 15, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp047_od5_s2_75 :
    pcp047_odBoxOk 5
      ⟨36725, 38773, 1024, 13, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp047_od5_s2_76 :
    pcp047_odBoxOk 5
      ⟨38773, 40821, 1024, 11, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp047_od5_s2_77 :
    pcp047_odBoxOk 5
      ⟨40821, 42869, 1024, 9, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp047_od5_s2_78 :
    pcp047_odBoxOk 5
      ⟨42869, 44917, 1024, 7, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp047_od5_s2_79 :
    pcp047_odBoxOk 5
      ⟨44917, 46965, 1024, 5, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp047_od5_s2_80 :
    pcp047_odBoxOk 5
      ⟨46965, 49152, 1024, 3, 3, 0, false⟩ = true := by
  decide +kernel
def pcp047_od5_s2_boxes_c0 : List OddFastBox :=
  [⟨7217, 7221, 1024, 47, 13, 1, false⟩, ⟨7221, 7229, 1024, 41, 13, 1, false⟩,
   ⟨7229, 7237, 1024, 41, 12, 1, false⟩, ⟨7237, 7253, 1024, 41, 14, 1, false⟩,
   ⟨7253, 7269, 1024, 41, 12, 1, false⟩, ⟨7269, 7285, 1024, 41, 12, 1, false⟩,
   ⟨7285, 7301, 1024, 41, 11, 1, false⟩, ⟨7301, 7317, 1024, 41, 11, 1, false⟩,
   ⟨7317, 7349, 1024, 41, 13, 1, false⟩, ⟨7349, 7381, 1024, 41, 12, 1, false⟩,
   ⟨7381, 7413, 1024, 41, 11, 1, false⟩, ⟨7413, 7445, 1024, 41, 10, 1, false⟩,
   ⟨7445, 7477, 1024, 41, 10, 1, false⟩, ⟨7477, 7509, 1024, 41, 10, 1, false⟩,
   ⟨7509, 7541, 1024, 41, 9, 1, false⟩, ⟨7541, 7605, 1024, 41, 12, 1, false⟩,
   ⟨7605, 7669, 1024, 41, 10, 1, false⟩, ⟨7669, 7733, 1024, 41, 9, 1, false⟩,
   ⟨7733, 7797, 1024, 41, 9, 1, false⟩, ⟨7797, 7861, 1024, 41, 9, 1, false⟩,
   ⟨7861, 7925, 1024, 41, 8, 1, false⟩, ⟨7925, 7989, 1024, 41, 8, 1, false⟩,
   ⟨7989, 8053, 1024, 41, 8, 1, false⟩, ⟨8053, 8181, 1024, 41, 11, 1, false⟩,
   ⟨8181, 8309, 1024, 41, 9, 1, false⟩, ⟨8309, 8437, 1024, 40, 8, 1, false⟩,
   ⟨8437, 8565, 1024, 40, 8, 1, false⟩, ⟨8565, 8693, 1024, 40, 7, 1, false⟩,
   ⟨8693, 8821, 1024, 40, 7, 1, false⟩, ⟨8821, 8949, 1024, 40, 7, 1, false⟩,
   ⟨8949, 9077, 1024, 40, 7, 1, false⟩, ⟨9077, 9205, 1024, 40, 6, 1, false⟩,
   ⟨9205, 9333, 1024, 40, 6, 1, false⟩, ⟨9333, 9589, 1024, 39, 9, 1, false⟩,
   ⟨9589, 9845, 1024, 39, 7, 1, false⟩, ⟨9845, 10101, 1024, 39, 7, 1, false⟩,
   ⟨10101, 10357, 1024, 39, 7, 1, false⟩, ⟨10357, 10613, 1024, 38, 6, 1, false⟩,
   ⟨10613, 10869, 1024, 38, 6, 1, false⟩, ⟨10869, 11125, 1024, 38, 6, 1, false⟩,
   ⟨11125, 11381, 1024, 38, 6, 1, false⟩, ⟨11381, 11637, 1024, 37, 6, 1, false⟩,
   ⟨11637, 11893, 1024, 37, 5, 1, false⟩, ⟨11893, 12149, 1024, 37, 5, 1, false⟩,
   ⟨12149, 12405, 1024, 37, 5, 1, false⟩, ⟨12405, 12661, 1024, 36, 5, 1, false⟩,
   ⟨12661, 12917, 1024, 36, 5, 1, false⟩, ⟨12917, 13173, 1024, 36, 5, 1, false⟩,
   ⟨13173, 13685, 1024, 36, 7, 1, false⟩, ⟨13685, 14197, 1024, 35, 7, 1, false⟩,
   ⟨14197, 14709, 1024, 35, 6, 1, false⟩, ⟨14709, 15221, 1024, 34, 6, 1, false⟩,
   ⟨15221, 15733, 1024, 34, 6, 1, false⟩, ⟨15733, 16245, 1024, 33, 5, 1, false⟩,
   ⟨16245, 16757, 1024, 33, 5, 1, false⟩, ⟨16757, 17269, 1024, 32, 6, 0, false⟩,
   ⟨17269, 17781, 1024, 32, 6, 0, false⟩, ⟨17781, 18293, 1024, 31, 5, 0, false⟩,
   ⟨18293, 18805, 1024, 31, 5, 0, false⟩, ⟨18805, 19317, 1024, 30, 5, 0, false⟩]
def pcp047_od5_s2_boxes_c1 : List OddFastBox :=
  [⟨19317, 19829, 1024, 30, 5, 0, false⟩, ⟨19829, 20341, 1024, 29, 4, 0, false⟩,
   ⟨20341, 21365, 1024, 29, 7, 1, false⟩, ⟨21365, 22389, 1024, 28, 6, 0, false⟩,
   ⟨22389, 23413, 1024, 27, 6, 0, false⟩, ⟨23413, 24437, 1024, 26, 5, 0, false⟩,
   ⟨24437, 25461, 1024, 25, 5, 0, false⟩, ⟨25461, 26485, 1024, 24, 5, 0, false⟩,
   ⟨26485, 27509, 1024, 23, 4, 0, false⟩, ⟨27509, 28533, 1024, 22, 4, 0, false⟩,
   ⟨28533, 29557, 1024, 21, 4, 0, false⟩, ⟨29557, 30581, 1024, 20, 4, 0, false⟩,
   ⟨30581, 32629, 1024, 19, 7, 0, false⟩, ⟨32629, 34677, 1024, 17, 6, 0, false⟩,
   ⟨34677, 36725, 1024, 15, 5, 0, false⟩, ⟨36725, 38773, 1024, 13, 5, 0, false⟩,
   ⟨38773, 40821, 1024, 11, 5, 0, false⟩, ⟨40821, 42869, 1024, 9, 4, 0, false⟩,
   ⟨42869, 44917, 1024, 7, 4, 0, false⟩, ⟨44917, 46965, 1024, 5, 4, 0, false⟩,
   ⟨46965, 49152, 1024, 3, 3, 0, false⟩]
def pcp047_od5_s2_boxes : List OddFastBox :=
  pcp047_od5_s2_boxes_c0 ++ pcp047_od5_s2_boxes_c1
private theorem pcp047_od5_s2_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp047_pPos pcp047_pNeg pcp047_pPosCol pcp047_pNegCol
      10340 10368 27765 27830 20000 5 48 1 49152 1024
      19317 1024 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp047_pPos pcp047_pNeg pcp047_pPosCol pcp047_pNegCol
      10340 10368 27765 27830 20000 5 48 1 49152 1024
      7217 1024 (pcp047_od5_s2_boxes_c0 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp047_od5_s2_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od5_s2_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od5_s2_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od5_s2_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od5_s2_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od5_s2_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od5_s2_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od5_s2_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od5_s2_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od5_s2_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od5_s2_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od5_s2_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od5_s2_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od5_s2_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od5_s2_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od5_s2_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od5_s2_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od5_s2_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od5_s2_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od5_s2_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od5_s2_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od5_s2_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od5_s2_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od5_s2_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od5_s2_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od5_s2_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od5_s2_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od5_s2_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od5_s2_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od5_s2_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od5_s2_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od5_s2_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od5_s2_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od5_s2_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od5_s2_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od5_s2_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od5_s2_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od5_s2_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od5_s2_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od5_s2_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od5_s2_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od5_s2_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od5_s2_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od5_s2_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od5_s2_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od5_s2_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od5_s2_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od5_s2_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od5_s2_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od5_s2_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od5_s2_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od5_s2_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od5_s2_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od5_s2_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od5_s2_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od5_s2_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od5_s2_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od5_s2_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od5_s2_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od5_s2_59 <|
  hr
private theorem pcp047_od5_s2_ok_last :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp047_pPos pcp047_pNeg pcp047_pPosCol pcp047_pNegCol
      10340 10368 27765 27830 20000 5 48 1 49152 1024
      19317 1024 pcp047_od5_s2_boxes_c1 = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp047_od5_s2_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od5_s2_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od5_s2_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od5_s2_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od5_s2_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od5_s2_65 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od5_s2_66 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od5_s2_67 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od5_s2_68 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od5_s2_69 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od5_s2_70 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od5_s2_71 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od5_s2_72 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od5_s2_73 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od5_s2_74 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od5_s2_75 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od5_s2_76 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od5_s2_77 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od5_s2_78 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od5_s2_79 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od5_s2_80 <|
  checkOddSegFast_nil (by decide)
theorem pcp047_od5_s2_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp047_pPos pcp047_pNeg pcp047_pPosCol pcp047_pNegCol
      10340 10368 27765 27830 20000 5 48 1 49152 1024
      7217 1024 pcp047_od5_s2_boxes = true :=
  pcp047_od5_s2_ok_s0 <|
  pcp047_od5_s2_ok_last

theorem pcp047_od5_s2 :
    OnRect 10340 10368 27765 27830 20000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp047_alpha 48 1 5
        7217 1024 49152 1024) :=
  pcp047_oddSeg 5 7217 1024 (by decide) 49152 1024 (by decide)
    pcp047_od5_s2_boxes rfl pcp047_od5_s2_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
