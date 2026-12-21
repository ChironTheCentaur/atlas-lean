/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP042Core

/-!
# Parent Odd Continuum Chunk 5 for `[2057/4000,103/200]x[4281/3200,4311/3200]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp042_od5_s0_0 :
    pcp042_odBoxOk 5
      ⟨96, 97, 16, 42, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp042_od5_s0_1 :
    pcp042_odBoxOk 5
      ⟨97, 98, 16, 42, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp042_od5_s0_2 :
    pcp042_odBoxOk 5
      ⟨98, 99, 16, 42, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp042_od5_s0_3 :
    pcp042_odBoxOk 5
      ⟨198, 199, 32, 42, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp042_od5_s0_4 :
    pcp042_odBoxOk 5
      ⟨199, 200, 32, 42, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp042_od5_s0_5 :
    pcp042_odBoxOk 5
      ⟨200, 201, 32, 42, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp042_od5_s0_6 :
    pcp042_odBoxOk 5
      ⟨201, 202, 32, 42, 14, 4, true⟩ = true := by
  decide +kernel
theorem pcp042_od5_s0_7 :
    pcp042_odBoxOk 5
      ⟨404, 405, 64, 42, 14, 4, true⟩ = true := by
  decide +kernel
theorem pcp042_od5_s0_8 :
    pcp042_odBoxOk 5
      ⟨1620, 1621, 256, 48, 15, 4, true⟩ = true := by
  decide +kernel
theorem pcp042_od5_s0_9 :
    pcp042_odBoxOk 5
      ⟨6484, 6485, 1024, 48, 15, 5, true⟩ = true := by
  decide +kernel
def pcp042_od5_s0_boxes : List OddFastBox :=
  [⟨96, 97, 16, 42, 10, 1, true⟩, ⟨97, 98, 16, 42, 10, 1, true⟩, ⟨98, 99, 16, 42, 11, 1, true⟩,
   ⟨198, 199, 32, 42, 11, 1, true⟩, ⟨199, 200, 32, 42, 11, 1, true⟩,
   ⟨200, 201, 32, 42, 12, 1, true⟩, ⟨201, 202, 32, 42, 14, 4, true⟩,
   ⟨404, 405, 64, 42, 14, 4, true⟩, ⟨1620, 1621, 256, 48, 15, 4, true⟩,
   ⟨6484, 6485, 1024, 48, 15, 5, true⟩]
theorem pcp042_od5_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp042_pPos pcp042_pNeg pcp042_pPosCol pcp042_pNegCol
      8228 8240 21405 21555 16000 5 48 1 6485 1024 96 16 pcp042_od5_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp042_od5_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od5_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od5_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od5_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od5_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od5_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od5_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od5_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od5_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od5_s0_9 <|
  checkOddSegFast_nil (by decide)

theorem pcp042_od5_s0 :
    OnRect 8228 8240 21405 21555 16000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp042_alpha 48 1 5
        96 16 6485 1024) :=
  pcp042_oddSeg 5 96 16 (by decide) 6485 1024 (by decide)
    pcp042_od5_s0_boxes rfl pcp042_od5_s0_ok

theorem pcp042_od5_s1_0 :
    pcp042_odBoxOk 5
      ⟨7365, 7367, 1024, 47, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od5_s1_1 :
    pcp042_odBoxOk 5
      ⟨7367, 7371, 1024, 47, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od5_s1_2 :
    pcp042_odBoxOk 5
      ⟨7371, 7379, 1024, 41, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od5_s1_3 :
    pcp042_odBoxOk 5
      ⟨7379, 7395, 1024, 41, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od5_s1_4 :
    pcp042_odBoxOk 5
      ⟨7395, 7427, 1024, 41, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od5_s1_5 :
    pcp042_odBoxOk 5
      ⟨7427, 7459, 1024, 41, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od5_s1_6 :
    pcp042_odBoxOk 5
      ⟨7459, 7491, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od5_s1_7 :
    pcp042_odBoxOk 5
      ⟨7491, 7523, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od5_s1_8 :
    pcp042_odBoxOk 5
      ⟨7523, 7587, 1024, 41, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od5_s1_9 :
    pcp042_odBoxOk 5
      ⟨7587, 7651, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od5_s1_10 :
    pcp042_odBoxOk 5
      ⟨7651, 7715, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od5_s1_11 :
    pcp042_odBoxOk 5
      ⟨7715, 7779, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od5_s1_12 :
    pcp042_odBoxOk 5
      ⟨7779, 7843, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od5_s1_13 :
    pcp042_odBoxOk 5
      ⟨7843, 7971, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od5_s1_14 :
    pcp042_odBoxOk 5
      ⟨7971, 8099, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od5_s1_15 :
    pcp042_odBoxOk 5
      ⟨8099, 8227, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od5_s1_16 :
    pcp042_odBoxOk 5
      ⟨8227, 8355, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od5_s1_17 :
    pcp042_odBoxOk 5
      ⟨8355, 8483, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od5_s1_18 :
    pcp042_odBoxOk 5
      ⟨8483, 8611, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od5_s1_19 :
    pcp042_odBoxOk 5
      ⟨8611, 8867, 1024, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od5_s1_20 :
    pcp042_odBoxOk 5
      ⟨8867, 9123, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od5_s1_21 :
    pcp042_odBoxOk 5
      ⟨9123, 9379, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od5_s1_22 :
    pcp042_odBoxOk 5
      ⟨9379, 9635, 1024, 39, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od5_s1_23 :
    pcp042_odBoxOk 5
      ⟨9635, 9891, 1024, 39, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od5_s1_24 :
    pcp042_odBoxOk 5
      ⟨9891, 10147, 1024, 39, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od5_s1_25 :
    pcp042_odBoxOk 5
      ⟨10147, 10403, 1024, 39, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od5_s1_26 :
    pcp042_odBoxOk 5
      ⟨10403, 10915, 1024, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od5_s1_27 :
    pcp042_odBoxOk 5
      ⟨10915, 11427, 1024, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od5_s1_28 :
    pcp042_odBoxOk 5
      ⟨11427, 11939, 1024, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od5_s1_29 :
    pcp042_odBoxOk 5
      ⟨11939, 12451, 1024, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od5_s1_30 :
    pcp042_odBoxOk 5
      ⟨12451, 12963, 1024, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od5_s1_31 :
    pcp042_odBoxOk 5
      ⟨12963, 13475, 1024, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od5_s1_32 :
    pcp042_odBoxOk 5
      ⟨13475, 13987, 1024, 35, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp042_od5_s1_33 :
    pcp042_odBoxOk 5
      ⟨13987, 15011, 1024, 35, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od5_s1_34 :
    pcp042_odBoxOk 5
      ⟨15011, 16035, 1024, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od5_s1_35 :
    pcp042_odBoxOk 5
      ⟨16035, 17059, 1024, 33, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp042_od5_s1_36 :
    pcp042_odBoxOk 5
      ⟨17059, 18083, 1024, 32, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp042_od5_s1_37 :
    pcp042_odBoxOk 5
      ⟨18083, 19107, 1024, 31, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp042_od5_s1_38 :
    pcp042_odBoxOk 5
      ⟨19107, 20131, 1024, 30, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp042_od5_s1_39 :
    pcp042_odBoxOk 5
      ⟨20131, 21155, 1024, 29, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp042_od5_s1_40 :
    pcp042_odBoxOk 5
      ⟨21155, 23203, 1024, 28, 12, 0, false⟩ = true := by
  decide +kernel
theorem pcp042_od5_s1_41 :
    pcp042_odBoxOk 5
      ⟨23203, 25251, 1024, 26, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp042_od5_s1_42 :
    pcp042_odBoxOk 5
      ⟨25251, 27299, 1024, 24, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp042_od5_s1_43 :
    pcp042_odBoxOk 5
      ⟨27299, 29347, 1024, 22, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp042_od5_s1_44 :
    pcp042_odBoxOk 5
      ⟨29347, 31395, 1024, 20, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp042_od5_s1_45 :
    pcp042_odBoxOk 5
      ⟨31395, 33443, 1024, 18, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp042_od5_s1_46 :
    pcp042_odBoxOk 5
      ⟨33443, 35491, 1024, 16, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp042_od5_s1_47 :
    pcp042_odBoxOk 5
      ⟨35491, 37539, 1024, 14, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp042_od5_s1_48 :
    pcp042_odBoxOk 5
      ⟨37539, 41635, 1024, 12, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp042_od5_s1_49 :
    pcp042_odBoxOk 5
      ⟨41635, 45731, 1024, 8, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp042_od5_s1_50 :
    pcp042_odBoxOk 5
      ⟨45731, 49152, 1024, 4, 4, 0, false⟩ = true := by
  decide +kernel
def pcp042_od5_s1_boxes : List OddFastBox :=
  [⟨7365, 7367, 1024, 47, 13, 1, false⟩, ⟨7367, 7371, 1024, 47, 12, 1, false⟩,
   ⟨7371, 7379, 1024, 41, 12, 1, false⟩, ⟨7379, 7395, 1024, 41, 12, 1, false⟩,
   ⟨7395, 7427, 1024, 41, 13, 1, false⟩, ⟨7427, 7459, 1024, 41, 12, 1, false⟩,
   ⟨7459, 7491, 1024, 41, 11, 1, false⟩, ⟨7491, 7523, 1024, 41, 10, 1, false⟩,
   ⟨7523, 7587, 1024, 41, 12, 1, false⟩, ⟨7587, 7651, 1024, 41, 10, 1, false⟩,
   ⟨7651, 7715, 1024, 41, 10, 1, false⟩, ⟨7715, 7779, 1024, 41, 9, 1, false⟩,
   ⟨7779, 7843, 1024, 41, 9, 1, false⟩, ⟨7843, 7971, 1024, 41, 11, 1, false⟩,
   ⟨7971, 8099, 1024, 41, 9, 1, false⟩, ⟨8099, 8227, 1024, 41, 8, 1, false⟩,
   ⟨8227, 8355, 1024, 40, 8, 1, false⟩, ⟨8355, 8483, 1024, 40, 7, 1, false⟩,
   ⟨8483, 8611, 1024, 40, 7, 1, false⟩, ⟨8611, 8867, 1024, 40, 9, 1, false⟩,
   ⟨8867, 9123, 1024, 40, 8, 1, false⟩, ⟨9123, 9379, 1024, 40, 7, 1, false⟩,
   ⟨9379, 9635, 1024, 39, 6, 1, false⟩, ⟨9635, 9891, 1024, 39, 6, 1, false⟩,
   ⟨9891, 10147, 1024, 39, 6, 1, false⟩, ⟨10147, 10403, 1024, 39, 6, 1, false⟩,
   ⟨10403, 10915, 1024, 38, 8, 1, false⟩, ⟨10915, 11427, 1024, 38, 6, 1, false⟩,
   ⟨11427, 11939, 1024, 37, 6, 1, false⟩, ⟨11939, 12451, 1024, 37, 6, 1, false⟩,
   ⟨12451, 12963, 1024, 36, 5, 1, false⟩, ⟨12963, 13475, 1024, 36, 5, 1, false⟩,
   ⟨13475, 13987, 1024, 35, 6, 0, false⟩, ⟨13987, 15011, 1024, 35, 7, 1, false⟩,
   ⟨15011, 16035, 1024, 34, 6, 1, false⟩, ⟨16035, 17059, 1024, 33, 6, 0, false⟩,
   ⟨17059, 18083, 1024, 32, 6, 0, false⟩, ⟨18083, 19107, 1024, 31, 5, 0, false⟩,
   ⟨19107, 20131, 1024, 30, 5, 0, false⟩, ⟨20131, 21155, 1024, 29, 4, 0, false⟩,
   ⟨21155, 23203, 1024, 28, 12, 0, false⟩, ⟨23203, 25251, 1024, 26, 6, 0, false⟩,
   ⟨25251, 27299, 1024, 24, 6, 0, false⟩, ⟨27299, 29347, 1024, 22, 5, 0, false⟩,
   ⟨29347, 31395, 1024, 20, 5, 0, false⟩, ⟨31395, 33443, 1024, 18, 5, 0, false⟩,
   ⟨33443, 35491, 1024, 16, 4, 0, false⟩, ⟨35491, 37539, 1024, 14, 4, 0, false⟩,
   ⟨37539, 41635, 1024, 12, 6, 0, false⟩, ⟨41635, 45731, 1024, 8, 6, 0, false⟩,
   ⟨45731, 49152, 1024, 4, 4, 0, false⟩]
theorem pcp042_od5_s1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp042_pPos pcp042_pNeg pcp042_pPosCol pcp042_pNegCol
      8228 8240 21405 21555 16000 5 48 1 49152 1024 7365 1024 pcp042_od5_s1_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp042_od5_s1_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od5_s1_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od5_s1_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od5_s1_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od5_s1_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od5_s1_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od5_s1_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od5_s1_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od5_s1_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od5_s1_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od5_s1_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od5_s1_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od5_s1_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od5_s1_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od5_s1_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od5_s1_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od5_s1_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od5_s1_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od5_s1_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od5_s1_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od5_s1_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od5_s1_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od5_s1_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od5_s1_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od5_s1_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od5_s1_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od5_s1_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od5_s1_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od5_s1_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od5_s1_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od5_s1_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od5_s1_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od5_s1_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od5_s1_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od5_s1_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od5_s1_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od5_s1_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od5_s1_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od5_s1_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od5_s1_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od5_s1_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od5_s1_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od5_s1_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od5_s1_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od5_s1_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od5_s1_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od5_s1_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od5_s1_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od5_s1_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od5_s1_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od5_s1_50 <|
  checkOddSegFast_nil (by decide)

theorem pcp042_od5_s1 :
    OnRect 8228 8240 21405 21555 16000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp042_alpha 48 1 5
        7365 1024 49152 1024) :=
  pcp042_oddSeg 5 7365 1024 (by decide) 49152 1024 (by decide)
    pcp042_od5_s1_boxes rfl pcp042_od5_s1_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
