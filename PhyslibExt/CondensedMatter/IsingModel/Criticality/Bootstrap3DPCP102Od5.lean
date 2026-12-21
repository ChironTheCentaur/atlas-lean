/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP102Core

/-!
# Parent Odd Continuum Chunk 5 for `[1027/2000,103/200]x[2169/1600,1089/800]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp102_od5_s0_0 :
    pcp102_odBoxOk 5
      ⟨96, 97, 16, 42, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp102_od5_s0_1 :
    pcp102_odBoxOk 5
      ⟨97, 98, 16, 42, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp102_od5_s0_2 :
    pcp102_odBoxOk 5
      ⟨98, 99, 16, 42, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp102_od5_s0_3 :
    pcp102_odBoxOk 5
      ⟨198, 199, 32, 42, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp102_od5_s0_4 :
    pcp102_odBoxOk 5
      ⟨199, 200, 32, 42, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp102_od5_s0_5 :
    pcp102_odBoxOk 5
      ⟨200, 201, 32, 42, 14, 1, true⟩ = true := by
  decide +kernel
theorem pcp102_od5_s0_6 :
    pcp102_odBoxOk 5
      ⟨402, 403, 64, 42, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp102_od5_s0_7 :
    pcp102_odBoxOk 5
      ⟨403, 404, 64, 42, 14, 1, true⟩ = true := by
  decide +kernel
theorem pcp102_od5_s0_8 :
    pcp102_odBoxOk 5
      ⟨404, 405, 64, 42, 16, 4, true⟩ = true := by
  decide +kernel
theorem pcp102_od5_s0_9 :
    pcp102_odBoxOk 5
      ⟨810, 811, 128, 42, 14, 4, true⟩ = true := by
  decide +kernel
theorem pcp102_od5_s0_10 :
    pcp102_odBoxOk 5
      ⟨1622, 1623, 256, 48, 15, 4, true⟩ = true := by
  decide +kernel
theorem pcp102_od5_s0_11 :
    pcp102_odBoxOk 5
      ⟨3246, 3247, 512, 48, 17, 4, true⟩ = true := by
  decide +kernel
theorem pcp102_od5_s0_12 :
    pcp102_odBoxOk 5
      ⟨6494, 6495, 1024, 48, 16, 5, true⟩ = true := by
  decide +kernel
def pcp102_od5_s0_boxes : List OddFastBox :=
  [⟨96, 97, 16, 42, 10, 1, true⟩, ⟨97, 98, 16, 42, 10, 1, true⟩, ⟨98, 99, 16, 42, 13, 1, true⟩,
   ⟨198, 199, 32, 42, 11, 1, true⟩, ⟨199, 200, 32, 42, 12, 1, true⟩,
   ⟨200, 201, 32, 42, 14, 1, true⟩, ⟨402, 403, 64, 42, 13, 1, true⟩,
   ⟨403, 404, 64, 42, 14, 1, true⟩, ⟨404, 405, 64, 42, 16, 4, true⟩,
   ⟨810, 811, 128, 42, 14, 4, true⟩, ⟨1622, 1623, 256, 48, 15, 4, true⟩,
   ⟨3246, 3247, 512, 48, 17, 4, true⟩, ⟨6494, 6495, 1024, 48, 16, 5, true⟩]
theorem pcp102_od5_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp102_pPos pcp102_pNeg pcp102_pPosCol pcp102_pNegCol
      4108 4120 10845 10890 8000 5 48 1 6495 1024 96 16 pcp102_od5_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp102_od5_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od5_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od5_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od5_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od5_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od5_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od5_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od5_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od5_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od5_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od5_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od5_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od5_s0_12 <|
  checkOddSegFast_nil (by decide)

theorem pcp102_od5_s0 :
    OnRect 4108 4120 10845 10890 8000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp102_alpha 48 1 5
        96 16 6495 1024) :=
  pcp102_oddSeg 5 96 16 (by decide) 6495 1024 (by decide)
    pcp102_od5_s0_boxes rfl pcp102_od5_s0_ok

theorem pcp102_od5_s1_0 :
    pcp102_odBoxOk 5
      ⟨6543, 6545, 1024, 48, 15, 4, true⟩ = true := by
  decide +kernel
theorem pcp102_od5_s1_1 :
    pcp102_odBoxOk 5
      ⟨6545, 6549, 1024, 48, 15, 4, true⟩ = true := by
  decide +kernel
theorem pcp102_od5_s1_2 :
    pcp102_odBoxOk 5
      ⟨6549, 6557, 1024, 42, 14, 4, true⟩ = true := by
  decide +kernel
theorem pcp102_od5_s1_3 :
    pcp102_odBoxOk 5
      ⟨6557, 6565, 1024, 42, 14, 4, true⟩ = true := by
  decide +kernel
theorem pcp102_od5_s1_4 :
    pcp102_odBoxOk 5
      ⟨6565, 6581, 1024, 42, 15, 4, true⟩ = true := by
  decide +kernel
theorem pcp102_od5_s1_5 :
    pcp102_odBoxOk 5
      ⟨6581, 6597, 1024, 42, 14, 1, true⟩ = true := by
  decide +kernel
theorem pcp102_od5_s1_6 :
    pcp102_odBoxOk 5
      ⟨6597, 6613, 1024, 42, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp102_od5_s1_7 :
    pcp102_odBoxOk 5
      ⟨6613, 6629, 1024, 42, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp102_od5_s1_8 :
    pcp102_odBoxOk 5
      ⟨6629, 6645, 1024, 42, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp102_od5_s1_9 :
    pcp102_odBoxOk 5
      ⟨6645, 6677, 1024, 42, 14, 5, true⟩ = true := by
  decide +kernel
theorem pcp102_od5_s1_10 :
    pcp102_odBoxOk 5
      ⟨6677, 6693, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od5_s1_11 :
    pcp102_odBoxOk 5
      ⟨6693, 6709, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od5_s1_12 :
    pcp102_odBoxOk 5
      ⟨6709, 6725, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od5_s1_13 :
    pcp102_odBoxOk 5
      ⟨6725, 6741, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od5_s1_14 :
    pcp102_odBoxOk 5
      ⟨6741, 6773, 1024, 42, 15, 2, false⟩ = true := by
  decide +kernel
theorem pcp102_od5_s1_15 :
    pcp102_odBoxOk 5
      ⟨6773, 6805, 1024, 42, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od5_s1_16 :
    pcp102_odBoxOk 5
      ⟨6805, 6837, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od5_s1_17 :
    pcp102_odBoxOk 5
      ⟨6837, 6869, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od5_s1_18 :
    pcp102_odBoxOk 5
      ⟨6869, 6901, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od5_s1_19 :
    pcp102_odBoxOk 5
      ⟨6901, 6933, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od5_s1_20 :
    pcp102_odBoxOk 5
      ⟨6933, 6949, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od5_s1_21 :
    pcp102_odBoxOk 5
      ⟨6949, 6965, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od5_s1_22 :
    pcp102_odBoxOk 5
      ⟨6965, 6981, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od5_s1_23 :
    pcp102_odBoxOk 5
      ⟨6981, 6997, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od5_s1_24 :
    pcp102_odBoxOk 5
      ⟨6997, 7013, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od5_s1_25 :
    pcp102_odBoxOk 5
      ⟨7013, 7029, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od5_s1_26 :
    pcp102_odBoxOk 5
      ⟨7029, 7045, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od5_s1_27 :
    pcp102_odBoxOk 5
      ⟨7045, 7061, 1024, 42, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od5_s1_28 :
    pcp102_odBoxOk 5
      ⟨7061, 7069, 1024, 42, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od5_s1_29 :
    pcp102_odBoxOk 5
      ⟨7069, 7077, 1024, 42, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od5_s1_30 :
    pcp102_odBoxOk 5
      ⟨7077, 7081, 1024, 48, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od5_s1_31 :
    pcp102_odBoxOk 5
      ⟨7081, 7085, 1024, 48, 16, 2, false⟩ = true := by
  decide +kernel
theorem pcp102_od5_s1_32 :
    pcp102_odBoxOk 5
      ⟨7085, 7086, 1024, 48, 16, 2, false⟩ = true := by
  decide +kernel
def pcp102_od5_s1_boxes : List OddFastBox :=
  [⟨6543, 6545, 1024, 48, 15, 4, true⟩, ⟨6545, 6549, 1024, 48, 15, 4, true⟩,
   ⟨6549, 6557, 1024, 42, 14, 4, true⟩, ⟨6557, 6565, 1024, 42, 14, 4, true⟩,
   ⟨6565, 6581, 1024, 42, 15, 4, true⟩, ⟨6581, 6597, 1024, 42, 14, 1, true⟩,
   ⟨6597, 6613, 1024, 42, 13, 1, true⟩, ⟨6613, 6629, 1024, 42, 12, 1, true⟩,
   ⟨6629, 6645, 1024, 42, 12, 1, true⟩, ⟨6645, 6677, 1024, 42, 14, 5, true⟩,
   ⟨6677, 6693, 1024, 42, 12, 1, false⟩, ⟨6693, 6709, 1024, 42, 12, 1, false⟩,
   ⟨6709, 6725, 1024, 42, 12, 1, false⟩, ⟨6725, 6741, 1024, 42, 12, 1, false⟩,
   ⟨6741, 6773, 1024, 42, 15, 2, false⟩, ⟨6773, 6805, 1024, 42, 14, 1, false⟩,
   ⟨6805, 6837, 1024, 42, 13, 1, false⟩, ⟨6837, 6869, 1024, 42, 13, 1, false⟩,
   ⟨6869, 6901, 1024, 42, 13, 1, false⟩, ⟨6901, 6933, 1024, 42, 13, 1, false⟩,
   ⟨6933, 6949, 1024, 42, 12, 1, false⟩, ⟨6949, 6965, 1024, 42, 12, 1, false⟩,
   ⟨6965, 6981, 1024, 42, 12, 1, false⟩, ⟨6981, 6997, 1024, 42, 12, 1, false⟩,
   ⟨6997, 7013, 1024, 42, 12, 1, false⟩, ⟨7013, 7029, 1024, 42, 12, 1, false⟩,
   ⟨7029, 7045, 1024, 42, 13, 1, false⟩, ⟨7045, 7061, 1024, 42, 14, 1, false⟩,
   ⟨7061, 7069, 1024, 42, 14, 1, false⟩, ⟨7069, 7077, 1024, 42, 14, 1, false⟩,
   ⟨7077, 7081, 1024, 48, 15, 1, false⟩, ⟨7081, 7085, 1024, 48, 16, 2, false⟩,
   ⟨7085, 7086, 1024, 48, 16, 2, false⟩]
theorem pcp102_od5_s1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp102_pPos pcp102_pNeg pcp102_pPosCol pcp102_pNegCol
      4108 4120 10845 10890 8000 5 48 1 7086 1024 6543 1024 pcp102_od5_s1_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp102_od5_s1_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od5_s1_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od5_s1_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od5_s1_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od5_s1_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od5_s1_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od5_s1_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od5_s1_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od5_s1_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od5_s1_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od5_s1_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od5_s1_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od5_s1_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od5_s1_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od5_s1_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od5_s1_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od5_s1_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od5_s1_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od5_s1_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od5_s1_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od5_s1_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od5_s1_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od5_s1_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od5_s1_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od5_s1_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od5_s1_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od5_s1_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od5_s1_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od5_s1_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od5_s1_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od5_s1_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od5_s1_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od5_s1_32 <|
  checkOddSegFast_nil (by decide)

theorem pcp102_od5_s1 :
    OnRect 4108 4120 10845 10890 8000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp102_alpha 48 1 5
        6543 1024 7086 1024) :=
  pcp102_oddSeg 5 6543 1024 (by decide) 7086 1024 (by decide)
    pcp102_od5_s1_boxes rfl pcp102_od5_s1_ok

theorem pcp102_od5_s2_0 :
    pcp102_odBoxOk 5
      ⟨3623, 3624, 512, 47, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od5_s2_1 :
    pcp102_odBoxOk 5
      ⟨1812, 1813, 256, 47, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od5_s2_2 :
    pcp102_odBoxOk 5
      ⟨1813, 1815, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od5_s2_3 :
    pcp102_odBoxOk 5
      ⟨1815, 1819, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od5_s2_4 :
    pcp102_odBoxOk 5
      ⟨1819, 1823, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od5_s2_5 :
    pcp102_odBoxOk 5
      ⟨1823, 1827, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od5_s2_6 :
    pcp102_odBoxOk 5
      ⟨1827, 1835, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od5_s2_7 :
    pcp102_odBoxOk 5
      ⟨1835, 1843, 256, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od5_s2_8 :
    pcp102_odBoxOk 5
      ⟨1843, 1851, 256, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od5_s2_9 :
    pcp102_odBoxOk 5
      ⟨1851, 1859, 256, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od5_s2_10 :
    pcp102_odBoxOk 5
      ⟨1859, 1867, 256, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od5_s2_11 :
    pcp102_odBoxOk 5
      ⟨1867, 1883, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od5_s2_12 :
    pcp102_odBoxOk 5
      ⟨1883, 1899, 256, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od5_s2_13 :
    pcp102_odBoxOk 5
      ⟨1899, 1915, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od5_s2_14 :
    pcp102_odBoxOk 5
      ⟨1915, 1931, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od5_s2_15 :
    pcp102_odBoxOk 5
      ⟨1931, 1947, 256, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od5_s2_16 :
    pcp102_odBoxOk 5
      ⟨1947, 1963, 256, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od5_s2_17 :
    pcp102_odBoxOk 5
      ⟨1963, 1995, 256, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od5_s2_18 :
    pcp102_odBoxOk 5
      ⟨1995, 2027, 256, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od5_s2_19 :
    pcp102_odBoxOk 5
      ⟨2027, 2059, 256, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od5_s2_20 :
    pcp102_odBoxOk 5
      ⟨2059, 2091, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od5_s2_21 :
    pcp102_odBoxOk 5
      ⟨2091, 2123, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od5_s2_22 :
    pcp102_odBoxOk 5
      ⟨2123, 2155, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od5_s2_23 :
    pcp102_odBoxOk 5
      ⟨2155, 2219, 256, 40, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od5_s2_24 :
    pcp102_odBoxOk 5
      ⟨2219, 2283, 256, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od5_s2_25 :
    pcp102_odBoxOk 5
      ⟨2283, 2347, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od5_s2_26 :
    pcp102_odBoxOk 5
      ⟨2347, 2411, 256, 39, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od5_s2_27 :
    pcp102_odBoxOk 5
      ⟨2411, 2475, 256, 39, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od5_s2_28 :
    pcp102_odBoxOk 5
      ⟨2475, 2539, 256, 39, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od5_s2_29 :
    pcp102_odBoxOk 5
      ⟨2539, 2603, 256, 39, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od5_s2_30 :
    pcp102_odBoxOk 5
      ⟨2603, 2667, 256, 38, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od5_s2_31 :
    pcp102_odBoxOk 5
      ⟨2667, 2795, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od5_s2_32 :
    pcp102_odBoxOk 5
      ⟨2795, 2923, 256, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od5_s2_33 :
    pcp102_odBoxOk 5
      ⟨2923, 3051, 256, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od5_s2_34 :
    pcp102_odBoxOk 5
      ⟨3051, 3179, 256, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od5_s2_35 :
    pcp102_odBoxOk 5
      ⟨3179, 3307, 256, 36, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp102_od5_s2_36 :
    pcp102_odBoxOk 5
      ⟨3307, 3435, 256, 36, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp102_od5_s2_37 :
    pcp102_odBoxOk 5
      ⟨3435, 3563, 256, 35, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp102_od5_s2_38 :
    pcp102_odBoxOk 5
      ⟨3563, 3691, 256, 35, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp102_od5_s2_39 :
    pcp102_odBoxOk 5
      ⟨3691, 3947, 256, 34, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od5_s2_40 :
    pcp102_odBoxOk 5
      ⟨3947, 4203, 256, 33, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp102_od5_s2_41 :
    pcp102_odBoxOk 5
      ⟨4203, 4459, 256, 32, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp102_od5_s2_42 :
    pcp102_odBoxOk 5
      ⟨4459, 4715, 256, 31, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp102_od5_s2_43 :
    pcp102_odBoxOk 5
      ⟨4715, 4971, 256, 30, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp102_od5_s2_44 :
    pcp102_odBoxOk 5
      ⟨4971, 5227, 256, 29, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp102_od5_s2_45 :
    pcp102_odBoxOk 5
      ⟨5227, 5483, 256, 28, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp102_od5_s2_46 :
    pcp102_odBoxOk 5
      ⟨5483, 5739, 256, 27, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp102_od5_s2_47 :
    pcp102_odBoxOk 5
      ⟨5739, 5995, 256, 26, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp102_od5_s2_48 :
    pcp102_odBoxOk 5
      ⟨5995, 6507, 256, 25, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp102_od5_s2_49 :
    pcp102_odBoxOk 5
      ⟨6507, 7019, 256, 23, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp102_od5_s2_50 :
    pcp102_odBoxOk 5
      ⟨7019, 7531, 256, 21, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp102_od5_s2_51 :
    pcp102_odBoxOk 5
      ⟨7531, 8043, 256, 19, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp102_od5_s2_52 :
    pcp102_odBoxOk 5
      ⟨8043, 8555, 256, 17, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp102_od5_s2_53 :
    pcp102_odBoxOk 5
      ⟨8555, 9067, 256, 15, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp102_od5_s2_54 :
    pcp102_odBoxOk 5
      ⟨9067, 9579, 256, 13, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp102_od5_s2_55 :
    pcp102_odBoxOk 5
      ⟨9579, 10091, 256, 11, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp102_od5_s2_56 :
    pcp102_odBoxOk 5
      ⟨10091, 10603, 256, 9, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp102_od5_s2_57 :
    pcp102_odBoxOk 5
      ⟨10603, 11627, 256, 7, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp102_od5_s2_58 :
    pcp102_odBoxOk 5
      ⟨11627, 12288, 256, 3, 3, 0, false⟩ = true := by
  decide +kernel
def pcp102_od5_s2_boxes : List OddFastBox :=
  [⟨3623, 3624, 512, 47, 12, 1, false⟩, ⟨1812, 1813, 256, 47, 12, 1, false⟩,
   ⟨1813, 1815, 256, 41, 12, 1, false⟩, ⟨1815, 1819, 256, 41, 12, 1, false⟩,
   ⟨1819, 1823, 256, 41, 12, 1, false⟩, ⟨1823, 1827, 256, 41, 12, 1, false⟩,
   ⟨1827, 1835, 256, 41, 12, 1, false⟩, ⟨1835, 1843, 256, 41, 11, 1, false⟩,
   ⟨1843, 1851, 256, 41, 10, 1, false⟩, ⟨1851, 1859, 256, 41, 10, 1, false⟩,
   ⟨1859, 1867, 256, 41, 10, 1, false⟩, ⟨1867, 1883, 256, 41, 12, 1, false⟩,
   ⟨1883, 1899, 256, 41, 10, 1, false⟩, ⟨1899, 1915, 256, 41, 9, 1, false⟩,
   ⟨1915, 1931, 256, 41, 9, 1, false⟩, ⟨1931, 1947, 256, 41, 8, 1, false⟩,
   ⟨1947, 1963, 256, 41, 8, 1, false⟩, ⟨1963, 1995, 256, 41, 10, 1, false⟩,
   ⟨1995, 2027, 256, 41, 8, 1, false⟩, ⟨2027, 2059, 256, 41, 8, 1, false⟩,
   ⟨2059, 2091, 256, 40, 7, 1, false⟩, ⟨2091, 2123, 256, 40, 7, 1, false⟩,
   ⟨2123, 2155, 256, 40, 7, 1, false⟩, ⟨2155, 2219, 256, 40, 10, 1, false⟩,
   ⟨2219, 2283, 256, 40, 8, 1, false⟩, ⟨2283, 2347, 256, 40, 7, 1, false⟩,
   ⟨2347, 2411, 256, 39, 6, 1, false⟩, ⟨2411, 2475, 256, 39, 6, 1, false⟩,
   ⟨2475, 2539, 256, 39, 6, 1, false⟩, ⟨2539, 2603, 256, 39, 6, 1, false⟩,
   ⟨2603, 2667, 256, 38, 5, 1, false⟩, ⟨2667, 2795, 256, 38, 7, 1, false⟩,
   ⟨2795, 2923, 256, 38, 6, 1, false⟩, ⟨2923, 3051, 256, 37, 6, 1, false⟩,
   ⟨3051, 3179, 256, 37, 6, 1, false⟩, ⟨3179, 3307, 256, 36, 6, 0, false⟩,
   ⟨3307, 3435, 256, 36, 6, 0, false⟩, ⟨3435, 3563, 256, 35, 5, 0, false⟩,
   ⟨3563, 3691, 256, 35, 4, 0, false⟩, ⟨3691, 3947, 256, 34, 8, 1, false⟩,
   ⟨3947, 4203, 256, 33, 7, 0, false⟩, ⟨4203, 4459, 256, 32, 6, 0, false⟩,
   ⟨4459, 4715, 256, 31, 5, 0, false⟩, ⟨4715, 4971, 256, 30, 5, 0, false⟩,
   ⟨4971, 5227, 256, 29, 4, 0, false⟩, ⟨5227, 5483, 256, 28, 4, 0, false⟩,
   ⟨5483, 5739, 256, 27, 4, 0, false⟩, ⟨5739, 5995, 256, 26, 4, 0, false⟩,
   ⟨5995, 6507, 256, 25, 7, 0, false⟩, ⟨6507, 7019, 256, 23, 6, 0, false⟩,
   ⟨7019, 7531, 256, 21, 5, 0, false⟩, ⟨7531, 8043, 256, 19, 5, 0, false⟩,
   ⟨8043, 8555, 256, 17, 4, 0, false⟩, ⟨8555, 9067, 256, 15, 4, 0, false⟩,
   ⟨9067, 9579, 256, 13, 4, 0, false⟩, ⟨9579, 10091, 256, 11, 4, 0, false⟩,
   ⟨10091, 10603, 256, 9, 4, 0, false⟩, ⟨10603, 11627, 256, 7, 6, 0, false⟩,
   ⟨11627, 12288, 256, 3, 3, 0, false⟩]
theorem pcp102_od5_s2_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp102_pPos pcp102_pNeg pcp102_pPosCol pcp102_pNegCol
      4108 4120 10845 10890 8000 5 48 1 12288 256 3623 512 pcp102_od5_s2_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp102_od5_s2_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od5_s2_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od5_s2_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od5_s2_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od5_s2_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od5_s2_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od5_s2_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od5_s2_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od5_s2_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od5_s2_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od5_s2_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od5_s2_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od5_s2_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od5_s2_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od5_s2_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od5_s2_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od5_s2_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od5_s2_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od5_s2_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od5_s2_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od5_s2_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od5_s2_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od5_s2_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od5_s2_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od5_s2_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od5_s2_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od5_s2_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od5_s2_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od5_s2_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od5_s2_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od5_s2_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od5_s2_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od5_s2_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od5_s2_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od5_s2_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od5_s2_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od5_s2_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od5_s2_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od5_s2_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od5_s2_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od5_s2_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od5_s2_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od5_s2_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od5_s2_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od5_s2_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od5_s2_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od5_s2_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od5_s2_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od5_s2_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od5_s2_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od5_s2_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od5_s2_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od5_s2_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od5_s2_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od5_s2_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od5_s2_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od5_s2_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od5_s2_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od5_s2_58 <|
  checkOddSegFast_nil (by decide)

theorem pcp102_od5_s2 :
    OnRect 4108 4120 10845 10890 8000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp102_alpha 48 1 5
        3623 512 12288 256) :=
  pcp102_oddSeg 5 3623 512 (by decide) 12288 256 (by decide)
    pcp102_od5_s2_boxes rfl pcp102_od5_s2_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
