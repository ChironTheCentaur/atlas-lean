/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP042Core

/-!
# Parent Odd Continuum Chunk 7 for `[2057/4000,103/200]x[4281/3200,4311/3200]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp042_od7_s0_0 :
    pcp042_odBoxOk 7
      ⟨64, 65, 8, 40, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp042_od7_s0_1 :
    pcp042_odBoxOk 7
      ⟨130, 131, 16, 40, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp042_od7_s0_2 :
    pcp042_odBoxOk 7
      ⟨131, 132, 16, 40, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp042_od7_s0_3 :
    pcp042_odBoxOk 7
      ⟨132, 133, 16, 40, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp042_od7_s0_4 :
    pcp042_odBoxOk 7
      ⟨133, 134, 16, 40, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp042_od7_s0_5 :
    pcp042_odBoxOk 7
      ⟨134, 135, 16, 40, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp042_od7_s0_6 :
    pcp042_odBoxOk 7
      ⟨135, 136, 16, 40, 14, 5, true⟩ = true := by
  decide +kernel
theorem pcp042_od7_s0_7 :
    pcp042_odBoxOk 7
      ⟨272, 273, 32, 40, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od7_s0_8 :
    pcp042_odBoxOk 7
      ⟨273, 274, 32, 40, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od7_s0_9 :
    pcp042_odBoxOk 7
      ⟨274, 275, 32, 40, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od7_s0_10 :
    pcp042_odBoxOk 7
      ⟨550, 551, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od7_s0_11 :
    pcp042_odBoxOk 7
      ⟨551, 552, 64, 40, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od7_s0_12 :
    pcp042_odBoxOk 7
      ⟨552, 553, 64, 40, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od7_s0_13 :
    pcp042_odBoxOk 7
      ⟨553, 554, 64, 40, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od7_s0_14 :
    pcp042_odBoxOk 7
      ⟨1108, 1109, 128, 40, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od7_s0_15 :
    pcp042_odBoxOk 7
      ⟨4436, 4437, 512, 46, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od7_s0_16 :
    pcp042_odBoxOk 7
      ⟨4437, 4438, 512, 46, 17, 2, false⟩ = true := by
  decide +kernel
def pcp042_od7_s0_boxes : List OddFastBox :=
  [⟨64, 65, 8, 40, 11, 1, true⟩, ⟨130, 131, 16, 40, 9, 1, true⟩, ⟨131, 132, 16, 40, 9, 1, true⟩,
   ⟨132, 133, 16, 40, 10, 1, true⟩, ⟨133, 134, 16, 40, 10, 1, true⟩,
   ⟨134, 135, 16, 40, 11, 1, true⟩, ⟨135, 136, 16, 40, 14, 5, true⟩,
   ⟨272, 273, 32, 40, 11, 1, false⟩, ⟨273, 274, 32, 40, 12, 1, false⟩,
   ⟨274, 275, 32, 40, 13, 1, false⟩, ⟨550, 551, 64, 40, 11, 1, false⟩,
   ⟨551, 552, 64, 40, 12, 1, false⟩, ⟨552, 553, 64, 40, 12, 1, false⟩,
   ⟨553, 554, 64, 40, 15, 1, false⟩, ⟨1108, 1109, 128, 40, 15, 1, false⟩,
   ⟨4436, 4437, 512, 46, 15, 1, false⟩, ⟨4437, 4438, 512, 46, 17, 2, false⟩]
theorem pcp042_od7_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp042_pPos pcp042_pNeg pcp042_pPosCol pcp042_pNegCol
      8228 8240 21405 21555 16000 7 48 1 4438 512 64 8 pcp042_od7_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp042_od7_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od7_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od7_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od7_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od7_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od7_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od7_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od7_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od7_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od7_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od7_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od7_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od7_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od7_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od7_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od7_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od7_s0_16 <|
  checkOddSegFast_nil (by decide)

theorem pcp042_od7_s0 :
    OnRect 8228 8240 21405 21555 16000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp042_alpha 48 1 7
        64 8 4438 512) :=
  pcp042_oddSeg 7 64 8 (by decide) 4438 512 (by decide)
    pcp042_od7_s0_boxes rfl pcp042_od7_s0_ok

theorem pcp042_od7_s1_0 :
    pcp042_odBoxOk 7
      ⟨2271, 2272, 256, 46, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od7_s1_1 :
    pcp042_odBoxOk 7
      ⟨1136, 1137, 128, 40, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od7_s1_2 :
    pcp042_odBoxOk 7
      ⟨1137, 1139, 128, 40, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od7_s1_3 :
    pcp042_odBoxOk 7
      ⟨1139, 1141, 128, 40, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od7_s1_4 :
    pcp042_odBoxOk 7
      ⟨1141, 1145, 128, 40, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od7_s1_5 :
    pcp042_odBoxOk 7
      ⟨1145, 1149, 128, 40, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od7_s1_6 :
    pcp042_odBoxOk 7
      ⟨1149, 1153, 128, 40, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od7_s1_7 :
    pcp042_odBoxOk 7
      ⟨1153, 1157, 128, 39, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od7_s1_8 :
    pcp042_odBoxOk 7
      ⟨1157, 1165, 128, 39, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od7_s1_9 :
    pcp042_odBoxOk 7
      ⟨1165, 1173, 128, 39, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od7_s1_10 :
    pcp042_odBoxOk 7
      ⟨1173, 1181, 128, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od7_s1_11 :
    pcp042_odBoxOk 7
      ⟨1181, 1189, 128, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od7_s1_12 :
    pcp042_odBoxOk 7
      ⟨1189, 1197, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od7_s1_13 :
    pcp042_odBoxOk 7
      ⟨1197, 1213, 128, 39, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od7_s1_14 :
    pcp042_odBoxOk 7
      ⟨1213, 1229, 128, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od7_s1_15 :
    pcp042_odBoxOk 7
      ⟨1229, 1245, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od7_s1_16 :
    pcp042_odBoxOk 7
      ⟨1245, 1261, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od7_s1_17 :
    pcp042_odBoxOk 7
      ⟨1261, 1277, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od7_s1_18 :
    pcp042_odBoxOk 7
      ⟨1277, 1293, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od7_s1_19 :
    pcp042_odBoxOk 7
      ⟨1293, 1325, 128, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od7_s1_20 :
    pcp042_odBoxOk 7
      ⟨1325, 1357, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od7_s1_21 :
    pcp042_odBoxOk 7
      ⟨1357, 1389, 128, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od7_s1_22 :
    pcp042_odBoxOk 7
      ⟨1389, 1421, 128, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od7_s1_23 :
    pcp042_odBoxOk 7
      ⟨1421, 1453, 128, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od7_s1_24 :
    pcp042_odBoxOk 7
      ⟨1453, 1485, 128, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od7_s1_25 :
    pcp042_odBoxOk 7
      ⟨1485, 1549, 128, 37, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od7_s1_26 :
    pcp042_odBoxOk 7
      ⟨1549, 1613, 128, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od7_s1_27 :
    pcp042_odBoxOk 7
      ⟨1613, 1677, 128, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od7_s1_28 :
    pcp042_odBoxOk 7
      ⟨1677, 1741, 128, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od7_s1_29 :
    pcp042_odBoxOk 7
      ⟨1741, 1805, 128, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od7_s1_30 :
    pcp042_odBoxOk 7
      ⟨1805, 1869, 128, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od7_s1_31 :
    pcp042_odBoxOk 7
      ⟨1869, 1997, 128, 34, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od7_s1_32 :
    pcp042_odBoxOk 7
      ⟨1997, 2125, 128, 33, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od7_s1_33 :
    pcp042_odBoxOk 7
      ⟨2125, 2253, 128, 32, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp042_od7_s1_34 :
    pcp042_odBoxOk 7
      ⟨2253, 2381, 128, 31, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp042_od7_s1_35 :
    pcp042_odBoxOk 7
      ⟨2381, 2509, 128, 30, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp042_od7_s1_36 :
    pcp042_odBoxOk 7
      ⟨2509, 2637, 128, 29, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp042_od7_s1_37 :
    pcp042_odBoxOk 7
      ⟨2637, 2765, 128, 28, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp042_od7_s1_38 :
    pcp042_odBoxOk 7
      ⟨2765, 3021, 128, 27, 9, 0, false⟩ = true := by
  decide +kernel
theorem pcp042_od7_s1_39 :
    pcp042_odBoxOk 7
      ⟨3021, 3277, 128, 25, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp042_od7_s1_40 :
    pcp042_odBoxOk 7
      ⟨3277, 3533, 128, 23, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp042_od7_s1_41 :
    pcp042_odBoxOk 7
      ⟨3533, 3789, 128, 21, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp042_od7_s1_42 :
    pcp042_odBoxOk 7
      ⟨3789, 4045, 128, 19, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp042_od7_s1_43 :
    pcp042_odBoxOk 7
      ⟨4045, 4301, 128, 17, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp042_od7_s1_44 :
    pcp042_odBoxOk 7
      ⟨4301, 4557, 128, 15, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp042_od7_s1_45 :
    pcp042_odBoxOk 7
      ⟨4557, 5069, 128, 13, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp042_od7_s1_46 :
    pcp042_odBoxOk 7
      ⟨5069, 5581, 128, 9, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp042_od7_s1_47 :
    pcp042_odBoxOk 7
      ⟨5581, 6093, 128, 5, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp042_od7_s1_48 :
    pcp042_odBoxOk 7
      ⟨6093, 6144, 128, 1, 1, 0, false⟩ = true := by
  decide +kernel
def pcp042_od7_s1_boxes : List OddFastBox :=
  [⟨2271, 2272, 256, 46, 14, 1, false⟩, ⟨1136, 1137, 128, 40, 13, 1, false⟩,
   ⟨1137, 1139, 128, 40, 13, 1, false⟩, ⟨1139, 1141, 128, 40, 12, 1, false⟩,
   ⟨1141, 1145, 128, 40, 13, 1, false⟩, ⟨1145, 1149, 128, 40, 11, 1, false⟩,
   ⟨1149, 1153, 128, 40, 10, 1, false⟩, ⟨1153, 1157, 128, 39, 10, 1, false⟩,
   ⟨1157, 1165, 128, 39, 12, 1, false⟩, ⟨1165, 1173, 128, 39, 10, 1, false⟩,
   ⟨1173, 1181, 128, 39, 9, 1, false⟩, ⟨1181, 1189, 128, 39, 9, 1, false⟩,
   ⟨1189, 1197, 128, 39, 8, 1, false⟩, ⟨1197, 1213, 128, 39, 10, 1, false⟩,
   ⟨1213, 1229, 128, 39, 9, 1, false⟩, ⟨1229, 1245, 128, 39, 8, 1, false⟩,
   ⟨1245, 1261, 128, 39, 7, 1, false⟩, ⟨1261, 1277, 128, 39, 7, 1, false⟩,
   ⟨1277, 1293, 128, 39, 7, 1, false⟩, ⟨1293, 1325, 128, 38, 8, 1, false⟩,
   ⟨1325, 1357, 128, 38, 7, 1, false⟩, ⟨1357, 1389, 128, 38, 6, 1, false⟩,
   ⟨1389, 1421, 128, 38, 6, 1, false⟩, ⟨1421, 1453, 128, 37, 6, 1, false⟩,
   ⟨1453, 1485, 128, 37, 6, 1, false⟩, ⟨1485, 1549, 128, 37, 8, 1, false⟩,
   ⟨1549, 1613, 128, 36, 6, 1, false⟩, ⟨1613, 1677, 128, 36, 6, 1, false⟩,
   ⟨1677, 1741, 128, 35, 6, 1, false⟩, ⟨1741, 1805, 128, 35, 5, 1, false⟩,
   ⟨1805, 1869, 128, 34, 5, 1, false⟩, ⟨1869, 1997, 128, 34, 8, 1, false⟩,
   ⟨1997, 2125, 128, 33, 6, 1, false⟩, ⟨2125, 2253, 128, 32, 6, 0, false⟩,
   ⟨2253, 2381, 128, 31, 6, 0, false⟩, ⟨2381, 2509, 128, 30, 5, 0, false⟩,
   ⟨2509, 2637, 128, 29, 5, 0, false⟩, ⟨2637, 2765, 128, 28, 5, 0, false⟩,
   ⟨2765, 3021, 128, 27, 9, 0, false⟩, ⟨3021, 3277, 128, 25, 6, 0, false⟩,
   ⟨3277, 3533, 128, 23, 6, 0, false⟩, ⟨3533, 3789, 128, 21, 5, 0, false⟩,
   ⟨3789, 4045, 128, 19, 5, 0, false⟩, ⟨4045, 4301, 128, 17, 5, 0, false⟩,
   ⟨4301, 4557, 128, 15, 4, 0, false⟩, ⟨4557, 5069, 128, 13, 7, 0, false⟩,
   ⟨5069, 5581, 128, 9, 6, 0, false⟩, ⟨5581, 6093, 128, 5, 4, 0, false⟩,
   ⟨6093, 6144, 128, 1, 1, 0, false⟩]
theorem pcp042_od7_s1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp042_pPos pcp042_pNeg pcp042_pPosCol pcp042_pNegCol
      8228 8240 21405 21555 16000 7 48 1 6144 128 2271 256 pcp042_od7_s1_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp042_od7_s1_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od7_s1_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od7_s1_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od7_s1_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od7_s1_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od7_s1_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od7_s1_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od7_s1_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od7_s1_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od7_s1_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od7_s1_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od7_s1_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od7_s1_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od7_s1_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od7_s1_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od7_s1_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od7_s1_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od7_s1_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od7_s1_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od7_s1_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od7_s1_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od7_s1_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od7_s1_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od7_s1_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od7_s1_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od7_s1_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od7_s1_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od7_s1_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od7_s1_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od7_s1_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od7_s1_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od7_s1_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od7_s1_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od7_s1_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od7_s1_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od7_s1_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od7_s1_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od7_s1_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od7_s1_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od7_s1_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od7_s1_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od7_s1_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od7_s1_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od7_s1_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od7_s1_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od7_s1_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od7_s1_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od7_s1_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od7_s1_48 <|
  checkOddSegFast_nil (by decide)

theorem pcp042_od7_s1 :
    OnRect 8228 8240 21405 21555 16000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp042_alpha 48 1 7
        2271 256 6144 128) :=
  pcp042_oddSeg 7 2271 256 (by decide) 6144 128 (by decide)
    pcp042_od7_s1_boxes rfl pcp042_od7_s1_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
