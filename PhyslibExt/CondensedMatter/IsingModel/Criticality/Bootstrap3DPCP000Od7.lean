/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP000Core

/-!
# Parent Odd Continuum Chunk 7 for `[103/200,517/1000]x[174/125,5577/4000]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp000_od7_s0_0 :
    pcp000_odBoxOk 7
      ⟨64, 65, 8, 40, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp000_od7_s0_1 :
    pcp000_odBoxOk 7
      ⟨65, 66, 8, 40, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp000_od7_s0_2 :
    pcp000_odBoxOk 7
      ⟨66, 67, 8, 40, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp000_od7_s0_3 :
    pcp000_odBoxOk 7
      ⟨134, 135, 16, 40, 8, 1, true⟩ = true := by
  decide +kernel
theorem pcp000_od7_s0_4 :
    pcp000_odBoxOk 7
      ⟨135, 136, 16, 40, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp000_od7_s0_5 :
    pcp000_odBoxOk 7
      ⟨136, 137, 16, 40, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od7_s0_6 :
    pcp000_odBoxOk 7
      ⟨137, 138, 16, 40, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od7_s0_7 :
    pcp000_odBoxOk 7
      ⟨276, 277, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od7_s0_8 :
    pcp000_odBoxOk 7
      ⟨277, 278, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od7_s0_9 :
    pcp000_odBoxOk 7
      ⟨278, 279, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od7_s0_10 :
    pcp000_odBoxOk 7
      ⟨279, 280, 32, 40, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od7_s0_11 :
    pcp000_odBoxOk 7
      ⟨560, 561, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od7_s0_12 :
    pcp000_odBoxOk 7
      ⟨561, 562, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od7_s0_13 :
    pcp000_odBoxOk 7
      ⟨562, 563, 64, 40, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od7_s0_14 :
    pcp000_odBoxOk 7
      ⟨1126, 1127, 128, 40, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od7_s0_15 :
    pcp000_odBoxOk 7
      ⟨1127, 1128, 128, 40, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od7_s0_16 :
    pcp000_odBoxOk 7
      ⟨2256, 2257, 256, 46, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od7_s0_17 :
    pcp000_odBoxOk 7
      ⟨9028, 9029, 1024, 46, 18, 1, false⟩ = true := by
  decide +kernel
def pcp000_od7_s0_boxes : List OddFastBox :=
  [⟨64, 65, 8, 40, 9, 1, true⟩, ⟨65, 66, 8, 40, 9, 1, true⟩, ⟨66, 67, 8, 40, 10, 1, true⟩,
   ⟨134, 135, 16, 40, 8, 1, true⟩, ⟨135, 136, 16, 40, 9, 1, true⟩,
   ⟨136, 137, 16, 40, 10, 1, false⟩, ⟨137, 138, 16, 40, 11, 1, false⟩,
   ⟨276, 277, 32, 40, 9, 1, false⟩, ⟨277, 278, 32, 40, 10, 1, false⟩,
   ⟨278, 279, 32, 40, 10, 1, false⟩, ⟨279, 280, 32, 40, 11, 1, false⟩,
   ⟨560, 561, 64, 40, 10, 1, false⟩, ⟨561, 562, 64, 40, 11, 1, false⟩,
   ⟨562, 563, 64, 40, 12, 1, false⟩, ⟨1126, 1127, 128, 40, 12, 1, false⟩,
   ⟨1127, 1128, 128, 40, 14, 1, false⟩, ⟨2256, 2257, 256, 46, 15, 1, false⟩,
   ⟨9028, 9029, 1024, 46, 18, 1, false⟩]
theorem pcp000_od7_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp000_pPos pcp000_pNeg pcp000_pPosCol pcp000_pNegCol
      2060 2068 5568 5577 4000 7 48 1 9029 1024 64 8 pcp000_od7_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp000_od7_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od7_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od7_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od7_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od7_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od7_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od7_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od7_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od7_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od7_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od7_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od7_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od7_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od7_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od7_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od7_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od7_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od7_s0_17 <|
  checkOddSegFast_nil (by decide)

theorem pcp000_od7_s0 :
    OnRect 2060 2068 5568 5577 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp000_alpha 48 1 7
        64 8 9029 1024) :=
  pcp000_oddSeg 7 64 8 (by decide) 9029 1024 (by decide)
    pcp000_od7_s0_boxes rfl pcp000_od7_s0_ok

theorem pcp000_od7_s1_0 :
    pcp000_odBoxOk 7
      ⟨9061, 9063, 1024, 46, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od7_s1_1 :
    pcp000_odBoxOk 7
      ⟨9063, 9067, 1024, 46, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od7_s1_2 :
    pcp000_odBoxOk 7
      ⟨9067, 9075, 1024, 40, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od7_s1_3 :
    pcp000_odBoxOk 7
      ⟨9075, 9091, 1024, 40, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od7_s1_4 :
    pcp000_odBoxOk 7
      ⟨9091, 9123, 1024, 40, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od7_s1_5 :
    pcp000_odBoxOk 7
      ⟨9123, 9155, 1024, 40, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od7_s1_6 :
    pcp000_odBoxOk 7
      ⟨9155, 9187, 1024, 40, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od7_s1_7 :
    pcp000_odBoxOk 7
      ⟨9187, 9251, 1024, 40, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od7_s1_8 :
    pcp000_odBoxOk 7
      ⟨9251, 9315, 1024, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od7_s1_9 :
    pcp000_odBoxOk 7
      ⟨9315, 9379, 1024, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od7_s1_10 :
    pcp000_odBoxOk 7
      ⟨9379, 9443, 1024, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od7_s1_11 :
    pcp000_odBoxOk 7
      ⟨9443, 9571, 1024, 39, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od7_s1_12 :
    pcp000_odBoxOk 7
      ⟨9571, 9699, 1024, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od7_s1_13 :
    pcp000_odBoxOk 7
      ⟨9699, 9827, 1024, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od7_s1_14 :
    pcp000_odBoxOk 7
      ⟨9827, 9955, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od7_s1_15 :
    pcp000_odBoxOk 7
      ⟨9955, 10083, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od7_s1_16 :
    pcp000_odBoxOk 7
      ⟨10083, 10339, 1024, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od7_s1_17 :
    pcp000_odBoxOk 7
      ⟨10339, 10595, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od7_s1_18 :
    pcp000_odBoxOk 7
      ⟨10595, 10851, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od7_s1_19 :
    pcp000_odBoxOk 7
      ⟨10851, 11107, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od7_s1_20 :
    pcp000_odBoxOk 7
      ⟨11107, 11363, 1024, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od7_s1_21 :
    pcp000_odBoxOk 7
      ⟨11363, 11619, 1024, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od7_s1_22 :
    pcp000_odBoxOk 7
      ⟨11619, 11875, 1024, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od7_s1_23 :
    pcp000_odBoxOk 7
      ⟨11875, 12387, 1024, 37, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od7_s1_24 :
    pcp000_odBoxOk 7
      ⟨12387, 12899, 1024, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od7_s1_25 :
    pcp000_odBoxOk 7
      ⟨12899, 13411, 1024, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od7_s1_26 :
    pcp000_odBoxOk 7
      ⟨13411, 13923, 1024, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od7_s1_27 :
    pcp000_odBoxOk 7
      ⟨13923, 14435, 1024, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od7_s1_28 :
    pcp000_odBoxOk 7
      ⟨14435, 14947, 1024, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od7_s1_29 :
    pcp000_odBoxOk 7
      ⟨14947, 15459, 1024, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od7_s1_30 :
    pcp000_odBoxOk 7
      ⟨15459, 15971, 1024, 33, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp000_od7_s1_31 :
    pcp000_odBoxOk 7
      ⟨15971, 16483, 1024, 33, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp000_od7_s1_32 :
    pcp000_odBoxOk 7
      ⟨16483, 16995, 1024, 32, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp000_od7_s1_33 :
    pcp000_odBoxOk 7
      ⟨16995, 17507, 1024, 32, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp000_od7_s1_34 :
    pcp000_odBoxOk 7
      ⟨17507, 18531, 1024, 31, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od7_s1_35 :
    pcp000_odBoxOk 7
      ⟨18531, 19555, 1024, 30, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od7_s1_36 :
    pcp000_odBoxOk 7
      ⟨19555, 20579, 1024, 29, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp000_od7_s1_37 :
    pcp000_odBoxOk 7
      ⟨20579, 21603, 1024, 28, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp000_od7_s1_38 :
    pcp000_odBoxOk 7
      ⟨21603, 22627, 1024, 27, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp000_od7_s1_39 :
    pcp000_odBoxOk 7
      ⟨22627, 23651, 1024, 26, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp000_od7_s1_40 :
    pcp000_odBoxOk 7
      ⟨23651, 24675, 1024, 25, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp000_od7_s1_41 :
    pcp000_odBoxOk 7
      ⟨24675, 25699, 1024, 24, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp000_od7_s1_42 :
    pcp000_odBoxOk 7
      ⟨25699, 26723, 1024, 23, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp000_od7_s1_43 :
    pcp000_odBoxOk 7
      ⟨26723, 27747, 1024, 22, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp000_od7_s1_44 :
    pcp000_odBoxOk 7
      ⟨27747, 28771, 1024, 21, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp000_od7_s1_45 :
    pcp000_odBoxOk 7
      ⟨28771, 30819, 1024, 20, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od7_s1_46 :
    pcp000_odBoxOk 7
      ⟨30819, 32867, 1024, 18, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp000_od7_s1_47 :
    pcp000_odBoxOk 7
      ⟨32867, 34915, 1024, 16, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp000_od7_s1_48 :
    pcp000_odBoxOk 7
      ⟨34915, 36963, 1024, 14, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp000_od7_s1_49 :
    pcp000_odBoxOk 7
      ⟨36963, 39011, 1024, 12, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp000_od7_s1_50 :
    pcp000_odBoxOk 7
      ⟨39011, 41059, 1024, 10, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp000_od7_s1_51 :
    pcp000_odBoxOk 7
      ⟨41059, 43107, 1024, 8, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp000_od7_s1_52 :
    pcp000_odBoxOk 7
      ⟨43107, 45155, 1024, 6, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp000_od7_s1_53 :
    pcp000_odBoxOk 7
      ⟨90310, 94307, 2048, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp000_od7_s1_54 :
    pcp000_odBoxOk 7
      ⟨94307, 98304, 2048, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp000_od7_s1_boxes : List OddFastBox :=
  [⟨9061, 9063, 1024, 46, 12, 1, false⟩, ⟨9063, 9067, 1024, 46, 12, 1, false⟩,
   ⟨9067, 9075, 1024, 40, 12, 1, false⟩, ⟨9075, 9091, 1024, 40, 12, 1, false⟩,
   ⟨9091, 9123, 1024, 40, 13, 1, false⟩, ⟨9123, 9155, 1024, 40, 11, 1, false⟩,
   ⟨9155, 9187, 1024, 40, 10, 1, false⟩, ⟨9187, 9251, 1024, 40, 11, 1, false⟩,
   ⟨9251, 9315, 1024, 39, 9, 1, false⟩, ⟨9315, 9379, 1024, 39, 9, 1, false⟩,
   ⟨9379, 9443, 1024, 39, 8, 1, false⟩, ⟨9443, 9571, 1024, 39, 10, 1, false⟩,
   ⟨9571, 9699, 1024, 39, 8, 1, false⟩, ⟨9699, 9827, 1024, 39, 8, 1, false⟩,
   ⟨9827, 9955, 1024, 39, 7, 1, false⟩, ⟨9955, 10083, 1024, 39, 7, 1, false⟩,
   ⟨10083, 10339, 1024, 39, 9, 1, false⟩, ⟨10339, 10595, 1024, 38, 7, 1, false⟩,
   ⟨10595, 10851, 1024, 38, 7, 1, false⟩, ⟨10851, 11107, 1024, 38, 7, 1, false⟩,
   ⟨11107, 11363, 1024, 38, 6, 1, false⟩, ⟨11363, 11619, 1024, 37, 6, 1, false⟩,
   ⟨11619, 11875, 1024, 37, 6, 1, false⟩, ⟨11875, 12387, 1024, 37, 9, 1, false⟩,
   ⟨12387, 12899, 1024, 36, 7, 1, false⟩, ⟨12899, 13411, 1024, 36, 6, 1, false⟩,
   ⟨13411, 13923, 1024, 35, 6, 1, false⟩, ⟨13923, 14435, 1024, 35, 6, 1, false⟩,
   ⟨14435, 14947, 1024, 34, 5, 1, false⟩, ⟨14947, 15459, 1024, 34, 5, 1, false⟩,
   ⟨15459, 15971, 1024, 33, 7, 0, false⟩, ⟨15971, 16483, 1024, 33, 6, 0, false⟩,
   ⟨16483, 16995, 1024, 32, 5, 0, false⟩, ⟨16995, 17507, 1024, 32, 5, 0, false⟩,
   ⟨17507, 18531, 1024, 31, 7, 1, false⟩, ⟨18531, 19555, 1024, 30, 6, 1, false⟩,
   ⟨19555, 20579, 1024, 29, 7, 0, false⟩, ⟨20579, 21603, 1024, 28, 6, 0, false⟩,
   ⟨21603, 22627, 1024, 27, 6, 0, false⟩, ⟨22627, 23651, 1024, 26, 5, 0, false⟩,
   ⟨23651, 24675, 1024, 25, 5, 0, false⟩, ⟨24675, 25699, 1024, 24, 5, 0, false⟩,
   ⟨25699, 26723, 1024, 23, 5, 0, false⟩, ⟨26723, 27747, 1024, 22, 5, 0, false⟩,
   ⟨27747, 28771, 1024, 21, 4, 0, false⟩, ⟨28771, 30819, 1024, 20, 7, 1, false⟩,
   ⟨30819, 32867, 1024, 18, 6, 0, false⟩, ⟨32867, 34915, 1024, 16, 6, 0, false⟩,
   ⟨34915, 36963, 1024, 14, 6, 0, false⟩, ⟨36963, 39011, 1024, 12, 5, 0, false⟩,
   ⟨39011, 41059, 1024, 10, 5, 0, false⟩, ⟨41059, 43107, 1024, 8, 5, 0, false⟩,
   ⟨43107, 45155, 1024, 6, 5, 0, false⟩, ⟨90310, 94307, 2048, 4, 4, 0, false⟩,
   ⟨94307, 98304, 2048, 2, 2, 0, false⟩]
theorem pcp000_od7_s1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp000_pPos pcp000_pNeg pcp000_pPosCol pcp000_pNegCol
      2060 2068 5568 5577 4000 7 48 1 98304 2048 9061 1024 pcp000_od7_s1_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp000_od7_s1_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od7_s1_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od7_s1_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od7_s1_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od7_s1_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od7_s1_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od7_s1_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od7_s1_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od7_s1_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od7_s1_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od7_s1_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od7_s1_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od7_s1_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od7_s1_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od7_s1_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od7_s1_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od7_s1_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od7_s1_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od7_s1_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od7_s1_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od7_s1_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od7_s1_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od7_s1_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od7_s1_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od7_s1_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od7_s1_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od7_s1_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od7_s1_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od7_s1_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od7_s1_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od7_s1_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od7_s1_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od7_s1_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od7_s1_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od7_s1_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od7_s1_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od7_s1_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od7_s1_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od7_s1_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od7_s1_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od7_s1_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od7_s1_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od7_s1_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od7_s1_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od7_s1_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od7_s1_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od7_s1_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od7_s1_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od7_s1_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od7_s1_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od7_s1_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od7_s1_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od7_s1_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od7_s1_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od7_s1_54 <|
  checkOddSegFast_nil (by decide)

theorem pcp000_od7_s1 :
    OnRect 2060 2068 5568 5577 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp000_alpha 48 1 7
        9061 1024 98304 2048) :=
  pcp000_oddSeg 7 9061 1024 (by decide) 98304 2048 (by decide)
    pcp000_od7_s1_boxes rfl pcp000_od7_s1_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
