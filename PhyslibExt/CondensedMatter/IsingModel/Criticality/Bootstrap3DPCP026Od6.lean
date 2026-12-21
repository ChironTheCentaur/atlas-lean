/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP026Core

/-!
# Parent Odd Continuum Chunk 6 for `[1027/2000,103/200]x[51/40,257/200]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp026_od6_s0_0 :
    pcp026_odBoxOk 6
      ⟨112, 113, 16, 41, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp026_od6_s0_1 :
    pcp026_odBoxOk 6
      ⟨113, 114, 16, 41, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp026_od6_s0_2 :
    pcp026_odBoxOk 6
      ⟨114, 115, 16, 41, 13, 4, true⟩ = true := by
  decide +kernel
theorem pcp026_od6_s0_3 :
    pcp026_odBoxOk 6
      ⟨230, 231, 32, 41, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp026_od6_s0_4 :
    pcp026_odBoxOk 6
      ⟨231, 232, 32, 41, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp026_od6_s0_5 :
    pcp026_odBoxOk 6
      ⟨232, 233, 32, 41, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp026_od6_s0_6 :
    pcp026_odBoxOk 6
      ⟨233, 234, 32, 41, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp026_od6_s0_7 :
    pcp026_odBoxOk 6
      ⟨468, 469, 64, 41, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp026_od6_s0_8 :
    pcp026_odBoxOk 6
      ⟨469, 470, 64, 41, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp026_od6_s0_9 :
    pcp026_odBoxOk 6
      ⟨470, 471, 64, 41, 15, 5, true⟩ = true := by
  decide +kernel
theorem pcp026_od6_s0_10 :
    pcp026_odBoxOk 6
      ⟨1884, 1885, 256, 47, 15, 4, true⟩ = true := by
  decide +kernel
theorem pcp026_od6_s0_11 :
    pcp026_odBoxOk 6
      ⟨7540, 7541, 1024, 47, 15, 5, true⟩ = true := by
  decide +kernel
def pcp026_od6_s0_boxes : List OddFastBox :=
  [⟨112, 113, 16, 41, 11, 1, true⟩, ⟨113, 114, 16, 41, 12, 1, true⟩,
   ⟨114, 115, 16, 41, 13, 4, true⟩, ⟨230, 231, 32, 41, 11, 1, true⟩,
   ⟨231, 232, 32, 41, 11, 1, true⟩, ⟨232, 233, 32, 41, 12, 1, true⟩,
   ⟨233, 234, 32, 41, 13, 1, true⟩, ⟨468, 469, 64, 41, 12, 1, true⟩,
   ⟨469, 470, 64, 41, 13, 1, true⟩, ⟨470, 471, 64, 41, 15, 5, true⟩,
   ⟨1884, 1885, 256, 47, 15, 4, true⟩, ⟨7540, 7541, 1024, 47, 15, 5, true⟩]
theorem pcp026_od6_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp026_pPos pcp026_pNeg pcp026_pPosCol pcp026_pNegCol
      1027 1030 2550 2570 2000 6 48 1 7541 1024 112 16 pcp026_od6_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp026_od6_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od6_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od6_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od6_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od6_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od6_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od6_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od6_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od6_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od6_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od6_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od6_s0_11 <|
  checkOddSegFast_nil (by decide)

theorem pcp026_od6_s0 :
    OnRect 1027 1030 2550 2570 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp026_alpha 48 1 6
        112 16 7541 1024) :=
  pcp026_oddSeg 6 112 16 (by decide) 7541 1024 (by decide)
    pcp026_od6_s0_boxes rfl pcp026_od6_s0_ok

theorem pcp026_od6_s1_0 :
    pcp026_odBoxOk 6
      ⟨7765, 7767, 1024, 47, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp026_od6_s1_1 :
    pcp026_odBoxOk 6
      ⟨7767, 7771, 1024, 47, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp026_od6_s1_2 :
    pcp026_odBoxOk 6
      ⟨7771, 7779, 1024, 41, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp026_od6_s1_3 :
    pcp026_odBoxOk 6
      ⟨7779, 7795, 1024, 41, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp026_od6_s1_4 :
    pcp026_odBoxOk 6
      ⟨7795, 7811, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp026_od6_s1_5 :
    pcp026_odBoxOk 6
      ⟨7811, 7843, 1024, 41, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp026_od6_s1_6 :
    pcp026_odBoxOk 6
      ⟨7843, 7875, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp026_od6_s1_7 :
    pcp026_odBoxOk 6
      ⟨7875, 7907, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp026_od6_s1_8 :
    pcp026_odBoxOk 6
      ⟨7907, 7939, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp026_od6_s1_9 :
    pcp026_odBoxOk 6
      ⟨7939, 7971, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp026_od6_s1_10 :
    pcp026_odBoxOk 6
      ⟨7971, 8035, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp026_od6_s1_11 :
    pcp026_odBoxOk 6
      ⟨8035, 8099, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp026_od6_s1_12 :
    pcp026_odBoxOk 6
      ⟨8099, 8163, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp026_od6_s1_13 :
    pcp026_odBoxOk 6
      ⟨8163, 8227, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp026_od6_s1_14 :
    pcp026_odBoxOk 6
      ⟨8227, 8291, 1024, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp026_od6_s1_15 :
    pcp026_odBoxOk 6
      ⟨8291, 8355, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp026_od6_s1_16 :
    pcp026_odBoxOk 6
      ⟨8355, 8419, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp026_od6_s1_17 :
    pcp026_odBoxOk 6
      ⟨8419, 8547, 1024, 40, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp026_od6_s1_18 :
    pcp026_odBoxOk 6
      ⟨8547, 8675, 1024, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp026_od6_s1_19 :
    pcp026_odBoxOk 6
      ⟨8675, 8803, 1024, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp026_od6_s1_20 :
    pcp026_odBoxOk 6
      ⟨8803, 8931, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp026_od6_s1_21 :
    pcp026_odBoxOk 6
      ⟨8931, 9059, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp026_od6_s1_22 :
    pcp026_odBoxOk 6
      ⟨9059, 9187, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp026_od6_s1_23 :
    pcp026_odBoxOk 6
      ⟨9187, 9315, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp026_od6_s1_24 :
    pcp026_odBoxOk 6
      ⟨9315, 9443, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp026_od6_s1_25 :
    pcp026_odBoxOk 6
      ⟨9443, 9571, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp026_od6_s1_26 :
    pcp026_odBoxOk 6
      ⟨9571, 9699, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp026_od6_s1_27 :
    pcp026_odBoxOk 6
      ⟨9699, 9827, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp026_od6_s1_28 :
    pcp026_odBoxOk 6
      ⟨9827, 9955, 1024, 39, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp026_od6_s1_29 :
    pcp026_odBoxOk 6
      ⟨9955, 10211, 1024, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp026_od6_s1_30 :
    pcp026_odBoxOk 6
      ⟨10211, 10467, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp026_od6_s1_31 :
    pcp026_odBoxOk 6
      ⟨10467, 10723, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp026_od6_s1_32 :
    pcp026_odBoxOk 6
      ⟨10723, 10979, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp026_od6_s1_33 :
    pcp026_odBoxOk 6
      ⟨10979, 11235, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp026_od6_s1_34 :
    pcp026_odBoxOk 6
      ⟨11235, 11491, 1024, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp026_od6_s1_35 :
    pcp026_odBoxOk 6
      ⟨11491, 11747, 1024, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp026_od6_s1_36 :
    pcp026_odBoxOk 6
      ⟨11747, 12003, 1024, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp026_od6_s1_37 :
    pcp026_odBoxOk 6
      ⟨12003, 12259, 1024, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp026_od6_s1_38 :
    pcp026_odBoxOk 6
      ⟨12259, 12515, 1024, 37, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp026_od6_s1_39 :
    pcp026_odBoxOk 6
      ⟨12515, 12771, 1024, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp026_od6_s1_40 :
    pcp026_odBoxOk 6
      ⟨12771, 13027, 1024, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp026_od6_s1_41 :
    pcp026_odBoxOk 6
      ⟨13027, 13539, 1024, 36, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp026_od6_s1_42 :
    pcp026_odBoxOk 6
      ⟨13539, 14051, 1024, 35, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp026_od6_s1_43 :
    pcp026_odBoxOk 6
      ⟨14051, 14563, 1024, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp026_od6_s1_44 :
    pcp026_odBoxOk 6
      ⟨14563, 15075, 1024, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp026_od6_s1_45 :
    pcp026_odBoxOk 6
      ⟨15075, 15587, 1024, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp026_od6_s1_46 :
    pcp026_odBoxOk 6
      ⟨15587, 16099, 1024, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp026_od6_s1_47 :
    pcp026_odBoxOk 6
      ⟨16099, 16611, 1024, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp026_od6_s1_48 :
    pcp026_odBoxOk 6
      ⟨16611, 17123, 1024, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp026_od6_s1_49 :
    pcp026_odBoxOk 6
      ⟨17123, 17635, 1024, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp026_od6_s1_50 :
    pcp026_odBoxOk 6
      ⟨17635, 18147, 1024, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp026_od6_s1_51 :
    pcp026_odBoxOk 6
      ⟨18147, 18659, 1024, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp026_od6_s1_52 :
    pcp026_odBoxOk 6
      ⟨18659, 19683, 1024, 30, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp026_od6_s1_53 :
    pcp026_odBoxOk 6
      ⟨19683, 20707, 1024, 29, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp026_od6_s1_54 :
    pcp026_odBoxOk 6
      ⟨20707, 21731, 1024, 28, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp026_od6_s1_55 :
    pcp026_odBoxOk 6
      ⟨21731, 22755, 1024, 27, 8, 0, false⟩ = true := by
  decide +kernel
theorem pcp026_od6_s1_56 :
    pcp026_odBoxOk 6
      ⟨22755, 23779, 1024, 26, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp026_od6_s1_57 :
    pcp026_odBoxOk 6
      ⟨23779, 24803, 1024, 25, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp026_od6_s1_58 :
    pcp026_odBoxOk 6
      ⟨24803, 25827, 1024, 24, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp026_od6_s1_59 :
    pcp026_odBoxOk 6
      ⟨25827, 26851, 1024, 23, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp026_od6_s1_60 :
    pcp026_odBoxOk 6
      ⟨26851, 27875, 1024, 22, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp026_od6_s1_61 :
    pcp026_odBoxOk 6
      ⟨27875, 28899, 1024, 21, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp026_od6_s1_62 :
    pcp026_odBoxOk 6
      ⟨28899, 30947, 1024, 20, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp026_od6_s1_63 :
    pcp026_odBoxOk 6
      ⟨30947, 32995, 1024, 18, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp026_od6_s1_64 :
    pcp026_odBoxOk 6
      ⟨32995, 35043, 1024, 16, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp026_od6_s1_65 :
    pcp026_odBoxOk 6
      ⟨35043, 37091, 1024, 14, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp026_od6_s1_66 :
    pcp026_odBoxOk 6
      ⟨37091, 39139, 1024, 12, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp026_od6_s1_67 :
    pcp026_odBoxOk 6
      ⟨39139, 41187, 1024, 10, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp026_od6_s1_68 :
    pcp026_odBoxOk 6
      ⟨41187, 43235, 1024, 8, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp026_od6_s1_69 :
    pcp026_odBoxOk 6
      ⟨43235, 45283, 1024, 6, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp026_od6_s1_70 :
    pcp026_odBoxOk 6
      ⟨90566, 94435, 2048, 4, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp026_od6_s1_71 :
    pcp026_odBoxOk 6
      ⟨94435, 98304, 2048, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp026_od6_s1_boxes : List OddFastBox :=
  [⟨7765, 7767, 1024, 47, 13, 1, false⟩, ⟨7767, 7771, 1024, 47, 13, 1, false⟩,
   ⟨7771, 7779, 1024, 41, 13, 1, false⟩, ⟨7779, 7795, 1024, 41, 13, 1, false⟩,
   ⟨7795, 7811, 1024, 41, 11, 1, false⟩, ⟨7811, 7843, 1024, 41, 13, 1, false⟩,
   ⟨7843, 7875, 1024, 41, 11, 1, false⟩, ⟨7875, 7907, 1024, 41, 11, 1, false⟩,
   ⟨7907, 7939, 1024, 41, 10, 1, false⟩, ⟨7939, 7971, 1024, 41, 10, 1, false⟩,
   ⟨7971, 8035, 1024, 41, 11, 1, false⟩, ⟨8035, 8099, 1024, 41, 10, 1, false⟩,
   ⟨8099, 8163, 1024, 41, 9, 1, false⟩, ⟨8163, 8227, 1024, 41, 9, 1, false⟩,
   ⟨8227, 8291, 1024, 40, 9, 1, false⟩, ⟨8291, 8355, 1024, 40, 8, 1, false⟩,
   ⟨8355, 8419, 1024, 40, 8, 1, false⟩, ⟨8419, 8547, 1024, 40, 11, 1, false⟩,
   ⟨8547, 8675, 1024, 40, 9, 1, false⟩, ⟨8675, 8803, 1024, 40, 9, 1, false⟩,
   ⟨8803, 8931, 1024, 40, 8, 1, false⟩, ⟨8931, 9059, 1024, 40, 8, 1, false⟩,
   ⟨9059, 9187, 1024, 40, 7, 1, false⟩, ⟨9187, 9315, 1024, 40, 7, 1, false⟩,
   ⟨9315, 9443, 1024, 39, 7, 1, false⟩, ⟨9443, 9571, 1024, 39, 7, 1, false⟩,
   ⟨9571, 9699, 1024, 39, 7, 1, false⟩, ⟨9699, 9827, 1024, 39, 7, 1, false⟩,
   ⟨9827, 9955, 1024, 39, 6, 1, false⟩, ⟨9955, 10211, 1024, 39, 9, 1, false⟩,
   ⟨10211, 10467, 1024, 39, 7, 1, false⟩, ⟨10467, 10723, 1024, 38, 7, 1, false⟩,
   ⟨10723, 10979, 1024, 38, 7, 1, false⟩, ⟨10979, 11235, 1024, 38, 7, 1, false⟩,
   ⟨11235, 11491, 1024, 38, 6, 1, false⟩, ⟨11491, 11747, 1024, 37, 6, 1, false⟩,
   ⟨11747, 12003, 1024, 37, 6, 1, false⟩, ⟨12003, 12259, 1024, 37, 6, 1, false⟩,
   ⟨12259, 12515, 1024, 37, 5, 1, false⟩, ⟨12515, 12771, 1024, 36, 5, 1, false⟩,
   ⟨12771, 13027, 1024, 36, 5, 1, false⟩, ⟨13027, 13539, 1024, 36, 9, 1, false⟩,
   ⟨13539, 14051, 1024, 35, 7, 1, false⟩, ⟨14051, 14563, 1024, 35, 6, 1, false⟩,
   ⟨14563, 15075, 1024, 34, 6, 1, false⟩, ⟨15075, 15587, 1024, 34, 5, 1, false⟩,
   ⟨15587, 16099, 1024, 33, 5, 1, false⟩, ⟨16099, 16611, 1024, 33, 5, 1, false⟩,
   ⟨16611, 17123, 1024, 32, 5, 1, false⟩, ⟨17123, 17635, 1024, 32, 5, 1, false⟩,
   ⟨17635, 18147, 1024, 31, 5, 1, false⟩, ⟨18147, 18659, 1024, 31, 5, 1, false⟩,
   ⟨18659, 19683, 1024, 30, 7, 1, false⟩, ⟨19683, 20707, 1024, 29, 6, 1, false⟩,
   ⟨20707, 21731, 1024, 28, 5, 1, false⟩, ⟨21731, 22755, 1024, 27, 8, 0, false⟩,
   ⟨22755, 23779, 1024, 26, 6, 0, false⟩, ⟨23779, 24803, 1024, 25, 5, 0, false⟩,
   ⟨24803, 25827, 1024, 24, 5, 0, false⟩, ⟨25827, 26851, 1024, 23, 5, 0, false⟩,
   ⟨26851, 27875, 1024, 22, 4, 0, false⟩, ⟨27875, 28899, 1024, 21, 4, 0, false⟩,
   ⟨28899, 30947, 1024, 20, 7, 1, false⟩, ⟨30947, 32995, 1024, 18, 6, 0, false⟩,
   ⟨32995, 35043, 1024, 16, 5, 0, false⟩, ⟨35043, 37091, 1024, 14, 5, 0, false⟩,
   ⟨37091, 39139, 1024, 12, 5, 0, false⟩, ⟨39139, 41187, 1024, 10, 5, 0, false⟩,
   ⟨41187, 43235, 1024, 8, 4, 0, false⟩, ⟨43235, 45283, 1024, 6, 4, 0, false⟩,
   ⟨90566, 94435, 2048, 4, 3, 0, false⟩, ⟨94435, 98304, 2048, 2, 2, 0, false⟩]
theorem pcp026_od6_s1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp026_pPos pcp026_pNeg pcp026_pPosCol pcp026_pNegCol
      1027 1030 2550 2570 2000 6 48 1 98304 2048 7765 1024 pcp026_od6_s1_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp026_od6_s1_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od6_s1_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od6_s1_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od6_s1_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od6_s1_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od6_s1_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od6_s1_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od6_s1_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od6_s1_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od6_s1_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od6_s1_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od6_s1_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od6_s1_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od6_s1_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od6_s1_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od6_s1_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od6_s1_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od6_s1_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od6_s1_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od6_s1_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od6_s1_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od6_s1_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od6_s1_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od6_s1_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od6_s1_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od6_s1_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od6_s1_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od6_s1_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od6_s1_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od6_s1_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od6_s1_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od6_s1_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od6_s1_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od6_s1_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od6_s1_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od6_s1_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od6_s1_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od6_s1_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od6_s1_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od6_s1_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od6_s1_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od6_s1_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od6_s1_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od6_s1_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od6_s1_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od6_s1_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od6_s1_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od6_s1_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od6_s1_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od6_s1_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od6_s1_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od6_s1_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od6_s1_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od6_s1_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od6_s1_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od6_s1_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od6_s1_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od6_s1_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od6_s1_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od6_s1_59 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od6_s1_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od6_s1_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od6_s1_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od6_s1_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od6_s1_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od6_s1_65 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od6_s1_66 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od6_s1_67 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od6_s1_68 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od6_s1_69 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od6_s1_70 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od6_s1_71 <|
  checkOddSegFast_nil (by decide)

theorem pcp026_od6_s1 :
    OnRect 1027 1030 2550 2570 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp026_alpha 48 1 6
        7765 1024 98304 2048) :=
  pcp026_oddSeg 6 7765 1024 (by decide) 98304 2048 (by decide)
    pcp026_od6_s1_boxes rfl pcp026_od6_s1_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
