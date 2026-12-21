/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP094Core

/-!
# Parent Odd Continuum Chunk 2 for `[1021/2000,64/125]x[501/400,101/80]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp094_od2_s0_0 :
    pcp094_odBoxOk 2
      ⟨24, 25, 8, 45, 11, 4, true⟩ = true := by
  decide +kernel
theorem pcp094_od2_s0_1 :
    pcp094_odBoxOk 2
      ⟨50, 51, 16, 45, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp094_od2_s0_2 :
    pcp094_odBoxOk 2
      ⟨51, 52, 16, 45, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp094_od2_s0_3 :
    pcp094_odBoxOk 2
      ⟨52, 53, 16, 45, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp094_od2_s0_4 :
    pcp094_odBoxOk 2
      ⟨53, 54, 16, 45, 15, 4, true⟩ = true := by
  decide +kernel
theorem pcp094_od2_s0_5 :
    pcp094_odBoxOk 2
      ⟨108, 109, 32, 45, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp094_od2_s0_6 :
    pcp094_odBoxOk 2
      ⟨109, 110, 32, 45, 14, 1, true⟩ = true := by
  decide +kernel
theorem pcp094_od2_s0_7 :
    pcp094_odBoxOk 2
      ⟨110, 111, 32, 45, 14, 5, true⟩ = true := by
  decide +kernel
theorem pcp094_od2_s0_8 :
    pcp094_odBoxOk 2
      ⟨222, 223, 64, 45, 15, 4, true⟩ = true := by
  decide +kernel
theorem pcp094_od2_s0_9 :
    pcp094_odBoxOk 2
      ⟨446, 447, 128, 45, 18, 4, true⟩ = true := by
  decide +kernel
theorem pcp094_od2_s0_10 :
    pcp094_odBoxOk 2
      ⟨894, 895, 256, 51, 15, 5, true⟩ = true := by
  decide +kernel
theorem pcp094_od2_s0_11 :
    pcp094_odBoxOk 2
      ⟨3580, 3581, 1024, 51, 16, 5, true⟩ = true := by
  decide +kernel
def pcp094_od2_s0_boxes : List OddFastBox :=
  [⟨24, 25, 8, 45, 11, 4, true⟩, ⟨50, 51, 16, 45, 10, 1, true⟩, ⟨51, 52, 16, 45, 11, 1, true⟩,
   ⟨52, 53, 16, 45, 12, 1, true⟩, ⟨53, 54, 16, 45, 15, 4, true⟩, ⟨108, 109, 32, 45, 12, 1, true⟩,
   ⟨109, 110, 32, 45, 14, 1, true⟩, ⟨110, 111, 32, 45, 14, 5, true⟩,
   ⟨222, 223, 64, 45, 15, 4, true⟩, ⟨446, 447, 128, 45, 18, 4, true⟩,
   ⟨894, 895, 256, 51, 15, 5, true⟩, ⟨3580, 3581, 1024, 51, 16, 5, true⟩]
theorem pcp094_od2_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp094_pPos pcp094_pNeg pcp094_pPosCol pcp094_pNegCol
      1021 1024 2505 2525 2000 2 48 1 3581 1024 24 8 pcp094_od2_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp094_od2_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od2_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od2_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od2_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od2_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od2_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od2_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od2_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od2_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od2_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od2_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od2_s0_11 <|
  checkOddSegFast_nil (by decide)

theorem pcp094_od2_s0 :
    OnRect 1021 1024 2505 2525 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp094_alpha 48 1 2
        24 8 3581 1024) :=
  pcp094_oddSeg 2 24 8 (by decide) 3581 1024 (by decide)
    pcp094_od2_s0_boxes rfl pcp094_od2_s0_ok

theorem pcp094_od2_s1_0 :
    pcp094_odBoxOk 2
      ⟨5037, 5039, 1024, 50, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp094_od2_s1_1 :
    pcp094_odBoxOk 2
      ⟨5039, 5043, 1024, 50, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp094_od2_s1_2 :
    pcp094_odBoxOk 2
      ⟨5043, 5051, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp094_od2_s1_3 :
    pcp094_odBoxOk 2
      ⟨5051, 5067, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp094_od2_s1_4 :
    pcp094_odBoxOk 2
      ⟨5067, 5099, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp094_od2_s1_5 :
    pcp094_odBoxOk 2
      ⟨5099, 5131, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp094_od2_s1_6 :
    pcp094_odBoxOk 2
      ⟨5131, 5163, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp094_od2_s1_7 :
    pcp094_odBoxOk 2
      ⟨5163, 5227, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp094_od2_s1_8 :
    pcp094_odBoxOk 2
      ⟨5227, 5291, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp094_od2_s1_9 :
    pcp094_odBoxOk 2
      ⟨5291, 5355, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp094_od2_s1_10 :
    pcp094_odBoxOk 2
      ⟨5355, 5419, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp094_od2_s1_11 :
    pcp094_odBoxOk 2
      ⟨5419, 5483, 1024, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp094_od2_s1_12 :
    pcp094_odBoxOk 2
      ⟨5483, 5547, 1024, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp094_od2_s1_13 :
    pcp094_odBoxOk 2
      ⟨5547, 5611, 1024, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp094_od2_s1_14 :
    pcp094_odBoxOk 2
      ⟨5611, 5675, 1024, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp094_od2_s1_15 :
    pcp094_odBoxOk 2
      ⟨5675, 5739, 1024, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp094_od2_s1_16 :
    pcp094_odBoxOk 2
      ⟨5739, 5867, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp094_od2_s1_17 :
    pcp094_odBoxOk 2
      ⟨5867, 5995, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp094_od2_s1_18 :
    pcp094_odBoxOk 2
      ⟨5995, 6123, 1024, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp094_od2_s1_19 :
    pcp094_odBoxOk 2
      ⟨6123, 6251, 1024, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp094_od2_s1_20 :
    pcp094_odBoxOk 2
      ⟨6251, 6379, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp094_od2_s1_21 :
    pcp094_odBoxOk 2
      ⟨6379, 6507, 1024, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp094_od2_s1_22 :
    pcp094_odBoxOk 2
      ⟨6507, 6635, 1024, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp094_od2_s1_23 :
    pcp094_odBoxOk 2
      ⟨6635, 6763, 1024, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp094_od2_s1_24 :
    pcp094_odBoxOk 2
      ⟨6763, 6891, 1024, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp094_od2_s1_25 :
    pcp094_odBoxOk 2
      ⟨6891, 7019, 1024, 42, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp094_od2_s1_26 :
    pcp094_odBoxOk 2
      ⟨7019, 7147, 1024, 42, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp094_od2_s1_27 :
    pcp094_odBoxOk 2
      ⟨7147, 7275, 1024, 42, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp094_od2_s1_28 :
    pcp094_odBoxOk 2
      ⟨7275, 7403, 1024, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp094_od2_s1_29 :
    pcp094_odBoxOk 2
      ⟨7403, 7531, 1024, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp094_od2_s1_30 :
    pcp094_odBoxOk 2
      ⟨7531, 7659, 1024, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp094_od2_s1_31 :
    pcp094_odBoxOk 2
      ⟨7659, 7787, 1024, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp094_od2_s1_32 :
    pcp094_odBoxOk 2
      ⟨7787, 7915, 1024, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp094_od2_s1_33 :
    pcp094_odBoxOk 2
      ⟨7915, 8043, 1024, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp094_od2_s1_34 :
    pcp094_odBoxOk 2
      ⟨8043, 8171, 1024, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp094_od2_s1_35 :
    pcp094_odBoxOk 2
      ⟨8171, 8299, 1024, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp094_od2_s1_36 :
    pcp094_odBoxOk 2
      ⟨8299, 8427, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp094_od2_s1_37 :
    pcp094_odBoxOk 2
      ⟨8427, 8555, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp094_od2_s1_38 :
    pcp094_odBoxOk 2
      ⟨8555, 8683, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp094_od2_s1_39 :
    pcp094_odBoxOk 2
      ⟨8683, 8811, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp094_od2_s1_40 :
    pcp094_odBoxOk 2
      ⟨8811, 8939, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp094_od2_s1_41 :
    pcp094_odBoxOk 2
      ⟨8939, 9067, 1024, 40, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp094_od2_s1_42 :
    pcp094_odBoxOk 2
      ⟨9067, 9323, 1024, 40, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp094_od2_s1_43 :
    pcp094_odBoxOk 2
      ⟨9323, 9579, 1024, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp094_od2_s1_44 :
    pcp094_odBoxOk 2
      ⟨9579, 9835, 1024, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp094_od2_s1_45 :
    pcp094_odBoxOk 2
      ⟨9835, 10091, 1024, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp094_od2_s1_46 :
    pcp094_odBoxOk 2
      ⟨10091, 10347, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp094_od2_s1_47 :
    pcp094_odBoxOk 2
      ⟨10347, 10603, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp094_od2_s1_48 :
    pcp094_odBoxOk 2
      ⟨10603, 10859, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp094_od2_s1_49 :
    pcp094_odBoxOk 2
      ⟨10859, 11115, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp094_od2_s1_50 :
    pcp094_odBoxOk 2
      ⟨11115, 11371, 1024, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp094_od2_s1_51 :
    pcp094_odBoxOk 2
      ⟨11371, 11627, 1024, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp094_od2_s1_52 :
    pcp094_odBoxOk 2
      ⟨11627, 11883, 1024, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp094_od2_s1_53 :
    pcp094_odBoxOk 2
      ⟨11883, 12139, 1024, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp094_od2_s1_54 :
    pcp094_odBoxOk 2
      ⟨12139, 12395, 1024, 37, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp094_od2_s1_55 :
    pcp094_odBoxOk 2
      ⟨12395, 12651, 1024, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp094_od2_s1_56 :
    pcp094_odBoxOk 2
      ⟨12651, 12907, 1024, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp094_od2_s1_57 :
    pcp094_odBoxOk 2
      ⟨12907, 13163, 1024, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp094_od2_s1_58 :
    pcp094_odBoxOk 2
      ⟨13163, 13675, 1024, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp094_od2_s1_59 :
    pcp094_odBoxOk 2
      ⟨13675, 14187, 1024, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp094_od2_s1_60 :
    pcp094_odBoxOk 2
      ⟨14187, 14699, 1024, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp094_od2_s1_61 :
    pcp094_odBoxOk 2
      ⟨14699, 15211, 1024, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp094_od2_s1_62 :
    pcp094_odBoxOk 2
      ⟨15211, 15723, 1024, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp094_od2_s1_63 :
    pcp094_odBoxOk 2
      ⟨15723, 16235, 1024, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp094_od2_s1_64 :
    pcp094_odBoxOk 2
      ⟨16235, 16747, 1024, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp094_od2_s1_65 :
    pcp094_odBoxOk 2
      ⟨16747, 17259, 1024, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp094_od2_s1_66 :
    pcp094_odBoxOk 2
      ⟨17259, 17771, 1024, 32, 4, 1, false⟩ = true := by
  decide +kernel
theorem pcp094_od2_s1_67 :
    pcp094_odBoxOk 2
      ⟨17771, 18283, 1024, 31, 4, 1, false⟩ = true := by
  decide +kernel
theorem pcp094_od2_s1_68 :
    pcp094_odBoxOk 2
      ⟨18283, 19307, 1024, 31, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp094_od2_s1_69 :
    pcp094_odBoxOk 2
      ⟨19307, 20331, 1024, 30, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp094_od2_s1_70 :
    pcp094_odBoxOk 2
      ⟨20331, 21355, 1024, 29, 8, 0, false⟩ = true := by
  decide +kernel
theorem pcp094_od2_s1_71 :
    pcp094_odBoxOk 2
      ⟨21355, 22379, 1024, 28, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp094_od2_s1_72 :
    pcp094_odBoxOk 2
      ⟨22379, 23403, 1024, 27, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp094_od2_s1_73 :
    pcp094_odBoxOk 2
      ⟨23403, 24427, 1024, 26, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp094_od2_s1_74 :
    pcp094_odBoxOk 2
      ⟨24427, 25451, 1024, 25, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp094_od2_s1_75 :
    pcp094_odBoxOk 2
      ⟨25451, 26475, 1024, 24, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp094_od2_s1_76 :
    pcp094_odBoxOk 2
      ⟨26475, 27499, 1024, 23, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp094_od2_s1_77 :
    pcp094_odBoxOk 2
      ⟨27499, 29547, 1024, 22, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp094_od2_s1_78 :
    pcp094_odBoxOk 2
      ⟨29547, 31595, 1024, 20, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp094_od2_s1_79 :
    pcp094_odBoxOk 2
      ⟨31595, 33643, 1024, 18, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp094_od2_s1_80 :
    pcp094_odBoxOk 2
      ⟨33643, 35691, 1024, 16, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp094_od2_s1_81 :
    pcp094_odBoxOk 2
      ⟨35691, 37739, 1024, 14, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp094_od2_s1_82 :
    pcp094_odBoxOk 2
      ⟨37739, 39787, 1024, 12, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp094_od2_s1_83 :
    pcp094_odBoxOk 2
      ⟨39787, 41835, 1024, 10, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp094_od2_s1_84 :
    pcp094_odBoxOk 2
      ⟨41835, 43883, 1024, 8, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp094_od2_s1_85 :
    pcp094_odBoxOk 2
      ⟨43883, 45931, 1024, 6, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp094_od2_s1_86 :
    pcp094_odBoxOk 2
      ⟨45931, 49152, 1024, 4, 4, 0, false⟩ = true := by
  decide +kernel
def pcp094_od2_s1_boxes_c0 : List OddFastBox :=
  [⟨5037, 5039, 1024, 50, 13, 1, false⟩, ⟨5039, 5043, 1024, 50, 12, 1, false⟩,
   ⟨5043, 5051, 1024, 44, 12, 1, false⟩, ⟨5051, 5067, 1024, 44, 12, 1, false⟩,
   ⟨5067, 5099, 1024, 44, 12, 1, false⟩, ⟨5099, 5131, 1024, 44, 11, 1, false⟩,
   ⟨5131, 5163, 1024, 43, 11, 1, false⟩, ⟨5163, 5227, 1024, 43, 12, 1, false⟩,
   ⟨5227, 5291, 1024, 43, 11, 1, false⟩, ⟨5291, 5355, 1024, 43, 10, 1, false⟩,
   ⟨5355, 5419, 1024, 43, 10, 1, false⟩, ⟨5419, 5483, 1024, 43, 9, 1, false⟩,
   ⟨5483, 5547, 1024, 43, 9, 1, false⟩, ⟨5547, 5611, 1024, 43, 9, 1, false⟩,
   ⟨5611, 5675, 1024, 43, 9, 1, false⟩, ⟨5675, 5739, 1024, 43, 9, 1, false⟩,
   ⟨5739, 5867, 1024, 43, 11, 1, false⟩, ⟨5867, 5995, 1024, 43, 10, 1, false⟩,
   ⟨5995, 6123, 1024, 43, 9, 1, false⟩, ⟨6123, 6251, 1024, 43, 9, 1, false⟩,
   ⟨6251, 6379, 1024, 42, 9, 1, false⟩, ⟨6379, 6507, 1024, 42, 8, 1, false⟩,
   ⟨6507, 6635, 1024, 42, 8, 1, false⟩, ⟨6635, 6763, 1024, 42, 8, 1, false⟩,
   ⟨6763, 6891, 1024, 42, 8, 1, false⟩, ⟨6891, 7019, 1024, 42, 7, 1, false⟩,
   ⟨7019, 7147, 1024, 42, 7, 1, false⟩, ⟨7147, 7275, 1024, 42, 7, 1, false⟩,
   ⟨7275, 7403, 1024, 41, 7, 1, false⟩, ⟨7403, 7531, 1024, 41, 7, 1, false⟩,
   ⟨7531, 7659, 1024, 41, 7, 1, false⟩, ⟨7659, 7787, 1024, 41, 7, 1, false⟩,
   ⟨7787, 7915, 1024, 41, 7, 1, false⟩, ⟨7915, 8043, 1024, 41, 7, 1, false⟩,
   ⟨8043, 8171, 1024, 41, 7, 1, false⟩, ⟨8171, 8299, 1024, 41, 7, 1, false⟩,
   ⟨8299, 8427, 1024, 40, 7, 1, false⟩, ⟨8427, 8555, 1024, 40, 7, 1, false⟩,
   ⟨8555, 8683, 1024, 40, 7, 1, false⟩, ⟨8683, 8811, 1024, 40, 7, 1, false⟩,
   ⟨8811, 8939, 1024, 40, 7, 1, false⟩, ⟨8939, 9067, 1024, 40, 6, 1, false⟩,
   ⟨9067, 9323, 1024, 40, 10, 1, false⟩, ⟨9323, 9579, 1024, 39, 9, 1, false⟩,
   ⟨9579, 9835, 1024, 39, 8, 1, false⟩, ⟨9835, 10091, 1024, 39, 8, 1, false⟩,
   ⟨10091, 10347, 1024, 39, 7, 1, false⟩, ⟨10347, 10603, 1024, 38, 7, 1, false⟩,
   ⟨10603, 10859, 1024, 38, 7, 1, false⟩, ⟨10859, 11115, 1024, 38, 7, 1, false⟩,
   ⟨11115, 11371, 1024, 38, 6, 1, false⟩, ⟨11371, 11627, 1024, 37, 6, 1, false⟩,
   ⟨11627, 11883, 1024, 37, 6, 1, false⟩, ⟨11883, 12139, 1024, 37, 6, 1, false⟩,
   ⟨12139, 12395, 1024, 37, 5, 1, false⟩, ⟨12395, 12651, 1024, 36, 5, 1, false⟩,
   ⟨12651, 12907, 1024, 36, 5, 1, false⟩, ⟨12907, 13163, 1024, 36, 5, 1, false⟩,
   ⟨13163, 13675, 1024, 36, 7, 1, false⟩, ⟨13675, 14187, 1024, 35, 6, 1, false⟩]
def pcp094_od2_s1_boxes_c1 : List OddFastBox :=
  [⟨14187, 14699, 1024, 35, 6, 1, false⟩, ⟨14699, 15211, 1024, 34, 5, 1, false⟩,
   ⟨15211, 15723, 1024, 34, 5, 1, false⟩, ⟨15723, 16235, 1024, 33, 5, 1, false⟩,
   ⟨16235, 16747, 1024, 33, 5, 1, false⟩, ⟨16747, 17259, 1024, 32, 5, 1, false⟩,
   ⟨17259, 17771, 1024, 32, 4, 1, false⟩, ⟨17771, 18283, 1024, 31, 4, 1, false⟩,
   ⟨18283, 19307, 1024, 31, 6, 1, false⟩, ⟨19307, 20331, 1024, 30, 6, 1, false⟩,
   ⟨20331, 21355, 1024, 29, 8, 0, false⟩, ⟨21355, 22379, 1024, 28, 6, 0, false⟩,
   ⟨22379, 23403, 1024, 27, 5, 0, false⟩, ⟨23403, 24427, 1024, 26, 5, 0, false⟩,
   ⟨24427, 25451, 1024, 25, 4, 0, false⟩, ⟨25451, 26475, 1024, 24, 4, 0, false⟩,
   ⟨26475, 27499, 1024, 23, 4, 0, false⟩, ⟨27499, 29547, 1024, 22, 6, 1, false⟩,
   ⟨29547, 31595, 1024, 20, 6, 0, false⟩, ⟨31595, 33643, 1024, 18, 5, 0, false⟩,
   ⟨33643, 35691, 1024, 16, 5, 0, false⟩, ⟨35691, 37739, 1024, 14, 5, 0, false⟩,
   ⟨37739, 39787, 1024, 12, 4, 0, false⟩, ⟨39787, 41835, 1024, 10, 4, 0, false⟩,
   ⟨41835, 43883, 1024, 8, 4, 0, false⟩, ⟨43883, 45931, 1024, 6, 4, 0, false⟩,
   ⟨45931, 49152, 1024, 4, 4, 0, false⟩]
def pcp094_od2_s1_boxes : List OddFastBox :=
  pcp094_od2_s1_boxes_c0 ++ pcp094_od2_s1_boxes_c1
private theorem pcp094_od2_s1_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp094_pPos pcp094_pNeg pcp094_pPosCol pcp094_pNegCol
      1021 1024 2505 2525 2000 2 48 1 49152 1024
      14187 1024 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp094_pPos pcp094_pNeg pcp094_pPosCol pcp094_pNegCol
      1021 1024 2505 2525 2000 2 48 1 49152 1024
      5037 1024 (pcp094_od2_s1_boxes_c0 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp094_od2_s1_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od2_s1_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od2_s1_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od2_s1_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od2_s1_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od2_s1_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od2_s1_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od2_s1_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od2_s1_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od2_s1_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od2_s1_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od2_s1_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od2_s1_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od2_s1_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od2_s1_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od2_s1_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od2_s1_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od2_s1_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od2_s1_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od2_s1_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od2_s1_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od2_s1_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od2_s1_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od2_s1_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od2_s1_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od2_s1_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od2_s1_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od2_s1_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od2_s1_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od2_s1_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od2_s1_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od2_s1_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od2_s1_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od2_s1_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od2_s1_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od2_s1_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od2_s1_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od2_s1_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od2_s1_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od2_s1_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od2_s1_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od2_s1_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od2_s1_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od2_s1_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od2_s1_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od2_s1_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od2_s1_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od2_s1_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od2_s1_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od2_s1_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od2_s1_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od2_s1_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od2_s1_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od2_s1_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od2_s1_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od2_s1_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od2_s1_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od2_s1_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od2_s1_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od2_s1_59 <|
  hr
private theorem pcp094_od2_s1_ok_last :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp094_pPos pcp094_pNeg pcp094_pPosCol pcp094_pNegCol
      1021 1024 2505 2525 2000 2 48 1 49152 1024
      14187 1024 pcp094_od2_s1_boxes_c1 = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp094_od2_s1_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od2_s1_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od2_s1_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od2_s1_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od2_s1_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od2_s1_65 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od2_s1_66 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od2_s1_67 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od2_s1_68 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od2_s1_69 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od2_s1_70 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od2_s1_71 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od2_s1_72 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od2_s1_73 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od2_s1_74 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od2_s1_75 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od2_s1_76 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od2_s1_77 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od2_s1_78 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od2_s1_79 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od2_s1_80 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od2_s1_81 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od2_s1_82 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od2_s1_83 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od2_s1_84 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od2_s1_85 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od2_s1_86 <|
  checkOddSegFast_nil (by decide)
theorem pcp094_od2_s1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp094_pPos pcp094_pNeg pcp094_pPosCol pcp094_pNegCol
      1021 1024 2505 2525 2000 2 48 1 49152 1024
      5037 1024 pcp094_od2_s1_boxes = true :=
  pcp094_od2_s1_ok_s0 <|
  pcp094_od2_s1_ok_last

theorem pcp094_od2_s1 :
    OnRect 1021 1024 2505 2525 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp094_alpha 48 1 2
        5037 1024 49152 1024) :=
  pcp094_oddSeg 2 5037 1024 (by decide) 49152 1024 (by decide)
    pcp094_od2_s1_boxes rfl pcp094_od2_s1_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
