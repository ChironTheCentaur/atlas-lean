/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP054Core

/-!
# Parent Odd Continuum Chunk 3 for `[1027/2000,103/200]x[133/100,267/200]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp054_od3_s0_0 :
    pcp054_odBoxOk 3
      ⟨64, 65, 16, 44, 15, 5, true⟩ = true := by
  decide +kernel
theorem pcp054_od3_s0_1 :
    pcp054_odBoxOk 3
      ⟨130, 131, 32, 44, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp054_od3_s0_2 :
    pcp054_odBoxOk 3
      ⟨131, 132, 32, 44, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp054_od3_s0_3 :
    pcp054_odBoxOk 3
      ⟨132, 133, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp054_od3_s0_4 :
    pcp054_odBoxOk 3
      ⟨133, 134, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp054_od3_s0_5 :
    pcp054_odBoxOk 3
      ⟨134, 135, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp054_od3_s0_6 :
    pcp054_odBoxOk 3
      ⟨135, 136, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp054_od3_s0_7 :
    pcp054_odBoxOk 3
      ⟨136, 137, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp054_od3_s0_8 :
    pcp054_odBoxOk 3
      ⟨137, 138, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp054_od3_s0_9 :
    pcp054_odBoxOk 3
      ⟨138, 139, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp054_od3_s0_10 :
    pcp054_odBoxOk 3
      ⟨139, 140, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp054_od3_s0_11 :
    pcp054_odBoxOk 3
      ⟨140, 141, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp054_od3_s0_12 :
    pcp054_odBoxOk 3
      ⟨141, 142, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp054_od3_s0_13 :
    pcp054_odBoxOk 3
      ⟨142, 143, 32, 44, 14, 1, true⟩ = true := by
  decide +kernel
theorem pcp054_od3_s0_14 :
    pcp054_odBoxOk 3
      ⟨143, 144, 32, 44, 14, 4, true⟩ = true := by
  decide +kernel
theorem pcp054_od3_s0_15 :
    pcp054_odBoxOk 3
      ⟨288, 289, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp054_od3_s0_16 :
    pcp054_odBoxOk 3
      ⟨289, 290, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp054_od3_s0_17 :
    pcp054_odBoxOk 3
      ⟨290, 291, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp054_od3_s0_18 :
    pcp054_odBoxOk 3
      ⟨291, 292, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp054_od3_s0_19 :
    pcp054_odBoxOk 3
      ⟨292, 293, 64, 44, 16, 1, false⟩ = true := by
  decide +kernel
theorem pcp054_od3_s0_20 :
    pcp054_odBoxOk 3
      ⟨586, 587, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp054_od3_s0_21 :
    pcp054_odBoxOk 3
      ⟨587, 588, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp054_od3_s0_22 :
    pcp054_odBoxOk 3
      ⟨588, 589, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp054_od3_s0_23 :
    pcp054_odBoxOk 3
      ⟨1178, 1179, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp054_od3_s0_24 :
    pcp054_odBoxOk 3
      ⟨1179, 1180, 256, 50, 16, 1, false⟩ = true := by
  decide +kernel
theorem pcp054_od3_s0_25 :
    pcp054_odBoxOk 3
      ⟨2360, 2361, 512, 50, 16, 1, false⟩ = true := by
  decide +kernel
theorem pcp054_od3_s0_26 :
    pcp054_odBoxOk 3
      ⟨2361, 2362, 512, 50, 18, 2, false⟩ = true := by
  decide +kernel
def pcp054_od3_s0_boxes : List OddFastBox :=
  [⟨64, 65, 16, 44, 15, 5, true⟩, ⟨130, 131, 32, 44, 11, 1, true⟩,
   ⟨131, 132, 32, 44, 11, 1, true⟩, ⟨132, 133, 32, 44, 12, 1, true⟩,
   ⟨133, 134, 32, 44, 12, 1, true⟩, ⟨134, 135, 32, 44, 12, 1, true⟩,
   ⟨135, 136, 32, 44, 12, 1, true⟩, ⟨136, 137, 32, 44, 12, 1, true⟩,
   ⟨137, 138, 32, 44, 12, 1, true⟩, ⟨138, 139, 32, 44, 12, 1, true⟩,
   ⟨139, 140, 32, 44, 13, 1, true⟩, ⟨140, 141, 32, 44, 13, 1, true⟩,
   ⟨141, 142, 32, 44, 13, 1, true⟩, ⟨142, 143, 32, 44, 14, 1, true⟩,
   ⟨143, 144, 32, 44, 14, 4, true⟩, ⟨288, 289, 64, 44, 13, 1, false⟩,
   ⟨289, 290, 64, 44, 13, 1, false⟩, ⟨290, 291, 64, 44, 14, 1, false⟩,
   ⟨291, 292, 64, 44, 14, 1, false⟩, ⟨292, 293, 64, 44, 16, 1, false⟩,
   ⟨586, 587, 128, 44, 14, 1, false⟩, ⟨587, 588, 128, 44, 14, 1, false⟩,
   ⟨588, 589, 128, 44, 15, 1, false⟩, ⟨1178, 1179, 256, 50, 15, 1, false⟩,
   ⟨1179, 1180, 256, 50, 16, 1, false⟩, ⟨2360, 2361, 512, 50, 16, 1, false⟩,
   ⟨2361, 2362, 512, 50, 18, 2, false⟩]
theorem pcp054_od3_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp054_pPos pcp054_pNeg pcp054_pPosCol pcp054_pNegCol
      1027 1030 2660 2670 2000 3 48 1 2362 512 64 16 pcp054_od3_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp054_od3_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od3_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od3_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od3_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od3_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od3_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od3_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od3_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od3_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od3_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od3_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od3_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od3_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od3_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od3_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od3_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od3_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od3_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od3_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od3_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od3_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od3_s0_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od3_s0_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od3_s0_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od3_s0_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od3_s0_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od3_s0_26 <|
  checkOddSegFast_nil (by decide)

theorem pcp054_od3_s0 :
    OnRect 1027 1030 2660 2670 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp054_alpha 48 1 3
        64 16 2362 512) :=
  pcp054_oddSeg 3 64 16 (by decide) 2362 512 (by decide)
    pcp054_od3_s0_boxes rfl pcp054_od3_s0_ok

theorem pcp054_od3_s1_0 :
    pcp054_odBoxOk 3
      ⟨1329, 1330, 256, 49, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp054_od3_s1_1 :
    pcp054_odBoxOk 3
      ⟨665, 666, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp054_od3_s1_2 :
    pcp054_odBoxOk 3
      ⟨333, 334, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp054_od3_s1_3 :
    pcp054_odBoxOk 3
      ⟨334, 335, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp054_od3_s1_4 :
    pcp054_odBoxOk 3
      ⟨335, 337, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp054_od3_s1_5 :
    pcp054_odBoxOk 3
      ⟨337, 339, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp054_od3_s1_6 :
    pcp054_odBoxOk 3
      ⟨339, 341, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp054_od3_s1_7 :
    pcp054_odBoxOk 3
      ⟨341, 343, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp054_od3_s1_8 :
    pcp054_odBoxOk 3
      ⟨343, 345, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp054_od3_s1_9 :
    pcp054_odBoxOk 3
      ⟨345, 349, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp054_od3_s1_10 :
    pcp054_odBoxOk 3
      ⟨349, 353, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp054_od3_s1_11 :
    pcp054_odBoxOk 3
      ⟨353, 357, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp054_od3_s1_12 :
    pcp054_odBoxOk 3
      ⟨357, 361, 64, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp054_od3_s1_13 :
    pcp054_odBoxOk 3
      ⟨361, 365, 64, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp054_od3_s1_14 :
    pcp054_odBoxOk 3
      ⟨365, 369, 64, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp054_od3_s1_15 :
    pcp054_odBoxOk 3
      ⟨369, 373, 64, 43, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp054_od3_s1_16 :
    pcp054_odBoxOk 3
      ⟨373, 377, 64, 43, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp054_od3_s1_17 :
    pcp054_odBoxOk 3
      ⟨377, 385, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp054_od3_s1_18 :
    pcp054_odBoxOk 3
      ⟨385, 393, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp054_od3_s1_19 :
    pcp054_odBoxOk 3
      ⟨393, 401, 64, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp054_od3_s1_20 :
    pcp054_odBoxOk 3
      ⟨401, 409, 64, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp054_od3_s1_21 :
    pcp054_odBoxOk 3
      ⟨409, 417, 64, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp054_od3_s1_22 :
    pcp054_odBoxOk 3
      ⟨417, 425, 64, 42, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp054_od3_s1_23 :
    pcp054_odBoxOk 3
      ⟨425, 433, 64, 42, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp054_od3_s1_24 :
    pcp054_odBoxOk 3
      ⟨433, 441, 64, 42, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp054_od3_s1_25 :
    pcp054_odBoxOk 3
      ⟨441, 449, 64, 42, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp054_od3_s1_26 :
    pcp054_odBoxOk 3
      ⟨449, 457, 64, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp054_od3_s1_27 :
    pcp054_odBoxOk 3
      ⟨457, 473, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp054_od3_s1_28 :
    pcp054_odBoxOk 3
      ⟨473, 489, 64, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp054_od3_s1_29 :
    pcp054_odBoxOk 3
      ⟨489, 505, 64, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp054_od3_s1_30 :
    pcp054_odBoxOk 3
      ⟨505, 521, 64, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp054_od3_s1_31 :
    pcp054_odBoxOk 3
      ⟨521, 537, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp054_od3_s1_32 :
    pcp054_odBoxOk 3
      ⟨537, 553, 64, 40, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp054_od3_s1_33 :
    pcp054_odBoxOk 3
      ⟨553, 569, 64, 40, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp054_od3_s1_34 :
    pcp054_odBoxOk 3
      ⟨569, 585, 64, 40, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp054_od3_s1_35 :
    pcp054_odBoxOk 3
      ⟨585, 601, 64, 39, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp054_od3_s1_36 :
    pcp054_odBoxOk 3
      ⟨601, 617, 64, 39, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp054_od3_s1_37 :
    pcp054_odBoxOk 3
      ⟨617, 633, 64, 39, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp054_od3_s1_38 :
    pcp054_odBoxOk 3
      ⟨633, 649, 64, 39, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp054_od3_s1_39 :
    pcp054_odBoxOk 3
      ⟨649, 665, 64, 38, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp054_od3_s1_40 :
    pcp054_odBoxOk 3
      ⟨665, 681, 64, 38, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp054_od3_s1_41 :
    pcp054_odBoxOk 3
      ⟨681, 697, 64, 38, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp054_od3_s1_42 :
    pcp054_odBoxOk 3
      ⟨697, 713, 64, 38, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp054_od3_s1_43 :
    pcp054_odBoxOk 3
      ⟨713, 745, 64, 37, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp054_od3_s1_44 :
    pcp054_odBoxOk 3
      ⟨745, 777, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp054_od3_s1_45 :
    pcp054_odBoxOk 3
      ⟨777, 809, 64, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp054_od3_s1_46 :
    pcp054_odBoxOk 3
      ⟨809, 841, 64, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp054_od3_s1_47 :
    pcp054_odBoxOk 3
      ⟨841, 873, 64, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp054_od3_s1_48 :
    pcp054_odBoxOk 3
      ⟨873, 905, 64, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp054_od3_s1_49 :
    pcp054_odBoxOk 3
      ⟨905, 937, 64, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp054_od3_s1_50 :
    pcp054_odBoxOk 3
      ⟨937, 969, 64, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp054_od3_s1_51 :
    pcp054_odBoxOk 3
      ⟨969, 1001, 64, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp054_od3_s1_52 :
    pcp054_odBoxOk 3
      ⟨1001, 1033, 64, 33, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp054_od3_s1_53 :
    pcp054_odBoxOk 3
      ⟨1033, 1065, 64, 32, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp054_od3_s1_54 :
    pcp054_odBoxOk 3
      ⟨1065, 1097, 64, 32, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp054_od3_s1_55 :
    pcp054_odBoxOk 3
      ⟨1097, 1129, 64, 31, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp054_od3_s1_56 :
    pcp054_odBoxOk 3
      ⟨1129, 1161, 64, 31, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp054_od3_s1_57 :
    pcp054_odBoxOk 3
      ⟨1161, 1193, 64, 30, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp054_od3_s1_58 :
    pcp054_odBoxOk 3
      ⟨1193, 1225, 64, 30, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp054_od3_s1_59 :
    pcp054_odBoxOk 3
      ⟨1225, 1289, 64, 29, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp054_od3_s1_60 :
    pcp054_odBoxOk 3
      ⟨1289, 1353, 64, 28, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp054_od3_s1_61 :
    pcp054_odBoxOk 3
      ⟨1353, 1417, 64, 27, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp054_od3_s1_62 :
    pcp054_odBoxOk 3
      ⟨1417, 1481, 64, 26, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp054_od3_s1_63 :
    pcp054_odBoxOk 3
      ⟨1481, 1545, 64, 25, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp054_od3_s1_64 :
    pcp054_odBoxOk 3
      ⟨1545, 1609, 64, 24, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp054_od3_s1_65 :
    pcp054_odBoxOk 3
      ⟨1609, 1673, 64, 23, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp054_od3_s1_66 :
    pcp054_odBoxOk 3
      ⟨1673, 1737, 64, 22, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp054_od3_s1_67 :
    pcp054_odBoxOk 3
      ⟨1737, 1801, 64, 21, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp054_od3_s1_68 :
    pcp054_odBoxOk 3
      ⟨1801, 1865, 64, 20, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp054_od3_s1_69 :
    pcp054_odBoxOk 3
      ⟨1865, 1929, 64, 19, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp054_od3_s1_70 :
    pcp054_odBoxOk 3
      ⟨1929, 1993, 64, 18, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp054_od3_s1_71 :
    pcp054_odBoxOk 3
      ⟨1993, 2057, 64, 17, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp054_od3_s1_72 :
    pcp054_odBoxOk 3
      ⟨2057, 2185, 64, 16, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp054_od3_s1_73 :
    pcp054_odBoxOk 3
      ⟨2185, 2313, 64, 14, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp054_od3_s1_74 :
    pcp054_odBoxOk 3
      ⟨2313, 2441, 64, 12, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp054_od3_s1_75 :
    pcp054_odBoxOk 3
      ⟨2441, 2569, 64, 10, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp054_od3_s1_76 :
    pcp054_odBoxOk 3
      ⟨2569, 2697, 64, 8, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp054_od3_s1_77 :
    pcp054_odBoxOk 3
      ⟨2697, 2825, 64, 6, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp054_od3_s1_78 :
    pcp054_odBoxOk 3
      ⟨5650, 5897, 128, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp054_od3_s1_79 :
    pcp054_odBoxOk 3
      ⟨5897, 6144, 128, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp054_od3_s1_boxes : List OddFastBox :=
  [⟨1329, 1330, 256, 49, 13, 1, false⟩, ⟨665, 666, 128, 43, 13, 1, false⟩,
   ⟨333, 334, 64, 43, 13, 1, false⟩, ⟨334, 335, 64, 43, 12, 1, false⟩,
   ⟨335, 337, 64, 43, 13, 1, false⟩, ⟨337, 339, 64, 43, 12, 1, false⟩,
   ⟨339, 341, 64, 43, 11, 1, false⟩, ⟨341, 343, 64, 43, 10, 1, false⟩,
   ⟨343, 345, 64, 43, 10, 1, false⟩, ⟨345, 349, 64, 43, 13, 1, false⟩,
   ⟨349, 353, 64, 43, 11, 1, false⟩, ⟨353, 357, 64, 43, 10, 1, false⟩,
   ⟨357, 361, 64, 43, 9, 1, false⟩, ⟨361, 365, 64, 43, 9, 1, false⟩,
   ⟨365, 369, 64, 43, 9, 1, false⟩, ⟨369, 373, 64, 43, 8, 1, false⟩,
   ⟨373, 377, 64, 43, 8, 1, false⟩, ⟨377, 385, 64, 43, 11, 1, false⟩,
   ⟨385, 393, 64, 42, 9, 1, false⟩, ⟨393, 401, 64, 42, 8, 1, false⟩,
   ⟨401, 409, 64, 42, 8, 1, false⟩, ⟨409, 417, 64, 42, 8, 1, false⟩,
   ⟨417, 425, 64, 42, 7, 1, false⟩, ⟨425, 433, 64, 42, 7, 1, false⟩,
   ⟨433, 441, 64, 42, 7, 1, false⟩, ⟨441, 449, 64, 42, 7, 1, false⟩,
   ⟨449, 457, 64, 41, 7, 1, false⟩, ⟨457, 473, 64, 41, 9, 1, false⟩,
   ⟨473, 489, 64, 41, 8, 1, false⟩, ⟨489, 505, 64, 41, 7, 1, false⟩,
   ⟨505, 521, 64, 41, 7, 1, false⟩, ⟨521, 537, 64, 40, 7, 1, false⟩,
   ⟨537, 553, 64, 40, 6, 1, false⟩, ⟨553, 569, 64, 40, 6, 1, false⟩,
   ⟨569, 585, 64, 40, 6, 1, false⟩, ⟨585, 601, 64, 39, 6, 1, false⟩,
   ⟨601, 617, 64, 39, 6, 1, false⟩, ⟨617, 633, 64, 39, 6, 1, false⟩,
   ⟨633, 649, 64, 39, 5, 1, false⟩, ⟨649, 665, 64, 38, 5, 1, false⟩,
   ⟨665, 681, 64, 38, 5, 1, false⟩, ⟨681, 697, 64, 38, 5, 1, false⟩,
   ⟨697, 713, 64, 38, 5, 1, false⟩, ⟨713, 745, 64, 37, 8, 1, false⟩,
   ⟨745, 777, 64, 37, 7, 1, false⟩, ⟨777, 809, 64, 36, 6, 1, false⟩,
   ⟨809, 841, 64, 36, 6, 1, false⟩, ⟨841, 873, 64, 35, 6, 1, false⟩,
   ⟨873, 905, 64, 35, 6, 1, false⟩, ⟨905, 937, 64, 34, 5, 1, false⟩,
   ⟨937, 969, 64, 34, 5, 1, false⟩, ⟨969, 1001, 64, 33, 5, 1, false⟩,
   ⟨1001, 1033, 64, 33, 6, 0, false⟩, ⟨1033, 1065, 64, 32, 6, 0, false⟩,
   ⟨1065, 1097, 64, 32, 5, 0, false⟩, ⟨1097, 1129, 64, 31, 5, 0, false⟩,
   ⟨1129, 1161, 64, 31, 5, 0, false⟩, ⟨1161, 1193, 64, 30, 5, 0, false⟩,
   ⟨1193, 1225, 64, 30, 5, 0, false⟩, ⟨1225, 1289, 64, 29, 7, 1, false⟩,
   ⟨1289, 1353, 64, 28, 6, 1, false⟩, ⟨1353, 1417, 64, 27, 6, 0, false⟩,
   ⟨1417, 1481, 64, 26, 6, 0, false⟩, ⟨1481, 1545, 64, 25, 5, 0, false⟩,
   ⟨1545, 1609, 64, 24, 5, 0, false⟩, ⟨1609, 1673, 64, 23, 5, 0, false⟩,
   ⟨1673, 1737, 64, 22, 4, 0, false⟩, ⟨1737, 1801, 64, 21, 4, 0, false⟩,
   ⟨1801, 1865, 64, 20, 4, 0, false⟩, ⟨1865, 1929, 64, 19, 4, 0, false⟩,
   ⟨1929, 1993, 64, 18, 4, 0, false⟩, ⟨1993, 2057, 64, 17, 4, 0, false⟩,
   ⟨2057, 2185, 64, 16, 7, 0, false⟩, ⟨2185, 2313, 64, 14, 6, 0, false⟩,
   ⟨2313, 2441, 64, 12, 5, 0, false⟩, ⟨2441, 2569, 64, 10, 5, 0, false⟩,
   ⟨2569, 2697, 64, 8, 5, 0, false⟩, ⟨2697, 2825, 64, 6, 4, 0, false⟩,
   ⟨5650, 5897, 128, 4, 4, 0, false⟩, ⟨5897, 6144, 128, 2, 2, 0, false⟩]
theorem pcp054_od3_s1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp054_pPos pcp054_pNeg pcp054_pPosCol pcp054_pNegCol
      1027 1030 2660 2670 2000 3 48 1 6144 128 1329 256 pcp054_od3_s1_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp054_od3_s1_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od3_s1_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od3_s1_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od3_s1_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od3_s1_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od3_s1_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od3_s1_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od3_s1_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od3_s1_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od3_s1_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od3_s1_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od3_s1_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od3_s1_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od3_s1_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od3_s1_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od3_s1_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od3_s1_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od3_s1_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od3_s1_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od3_s1_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od3_s1_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od3_s1_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od3_s1_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od3_s1_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od3_s1_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od3_s1_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od3_s1_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od3_s1_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od3_s1_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od3_s1_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od3_s1_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od3_s1_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od3_s1_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od3_s1_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od3_s1_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od3_s1_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od3_s1_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od3_s1_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od3_s1_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od3_s1_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od3_s1_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od3_s1_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od3_s1_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od3_s1_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od3_s1_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od3_s1_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od3_s1_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od3_s1_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od3_s1_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od3_s1_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od3_s1_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od3_s1_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od3_s1_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od3_s1_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od3_s1_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od3_s1_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od3_s1_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od3_s1_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od3_s1_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od3_s1_59 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od3_s1_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od3_s1_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od3_s1_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od3_s1_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od3_s1_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od3_s1_65 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od3_s1_66 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od3_s1_67 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od3_s1_68 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od3_s1_69 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od3_s1_70 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od3_s1_71 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od3_s1_72 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od3_s1_73 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od3_s1_74 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od3_s1_75 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od3_s1_76 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od3_s1_77 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od3_s1_78 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od3_s1_79 <|
  checkOddSegFast_nil (by decide)

theorem pcp054_od3_s1 :
    OnRect 1027 1030 2660 2670 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp054_alpha 48 1 3
        1329 256 6144 128) :=
  pcp054_oddSeg 3 1329 256 (by decide) 6144 128 (by decide)
    pcp054_od3_s1_boxes rfl pcp054_od3_s1_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
