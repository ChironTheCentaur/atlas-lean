/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP104Core

/-!
# Parent Odd Continuum Chunk 3 for `[64/125,1027/2000]x[2157/1600,1083/800]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp104_od3_s0_0 :
    pcp104_odBoxOk 3
      ⟨128, 129, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp104_od3_s0_1 :
    pcp104_odBoxOk 3
      ⟨129, 130, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp104_od3_s0_2 :
    pcp104_odBoxOk 3
      ⟨130, 131, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp104_od3_s0_3 :
    pcp104_odBoxOk 3
      ⟨131, 132, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp104_od3_s0_4 :
    pcp104_odBoxOk 3
      ⟨132, 133, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp104_od3_s0_5 :
    pcp104_odBoxOk 3
      ⟨133, 134, 32, 44, 14, 1, true⟩ = true := by
  decide +kernel
theorem pcp104_od3_s0_6 :
    pcp104_odBoxOk 3
      ⟨134, 135, 32, 44, 14, 1, true⟩ = true := by
  decide +kernel
theorem pcp104_od3_s0_7 :
    pcp104_odBoxOk 3
      ⟨135, 136, 32, 44, 15, 1, true⟩ = true := by
  decide +kernel
theorem pcp104_od3_s0_8 :
    pcp104_odBoxOk 3
      ⟨136, 137, 32, 44, 14, 4, true⟩ = true := by
  decide +kernel
theorem pcp104_od3_s0_9 :
    pcp104_odBoxOk 3
      ⟨274, 275, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
theorem pcp104_od3_s0_10 :
    pcp104_odBoxOk 3
      ⟨275, 276, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
theorem pcp104_od3_s0_11 :
    pcp104_odBoxOk 3
      ⟨276, 277, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
theorem pcp104_od3_s0_12 :
    pcp104_odBoxOk 3
      ⟨277, 278, 64, 44, 15, 1, true⟩ = true := by
  decide +kernel
theorem pcp104_od3_s0_13 :
    pcp104_odBoxOk 3
      ⟨278, 279, 64, 44, 16, 1, true⟩ = true := by
  decide +kernel
theorem pcp104_od3_s0_14 :
    pcp104_odBoxOk 3
      ⟨279, 280, 64, 44, 14, 4, true⟩ = true := by
  decide +kernel
theorem pcp104_od3_s0_15 :
    pcp104_odBoxOk 3
      ⟨280, 281, 64, 44, 14, 4, true⟩ = true := by
  decide +kernel
theorem pcp104_od3_s0_16 :
    pcp104_odBoxOk 3
      ⟨281, 282, 64, 44, 14, 4, true⟩ = true := by
  decide +kernel
theorem pcp104_od3_s0_17 :
    pcp104_odBoxOk 3
      ⟨282, 283, 64, 44, 15, 4, true⟩ = true := by
  decide +kernel
theorem pcp104_od3_s0_18 :
    pcp104_odBoxOk 3
      ⟨283, 284, 64, 44, 16, 4, true⟩ = true := by
  decide +kernel
theorem pcp104_od3_s0_19 :
    pcp104_odBoxOk 3
      ⟨284, 285, 64, 44, 16, 5, true⟩ = true := by
  decide +kernel
theorem pcp104_od3_s0_20 :
    pcp104_odBoxOk 3
      ⟨285, 286, 64, 44, 16, 5, true⟩ = true := by
  decide +kernel
theorem pcp104_od3_s0_21 :
    pcp104_odBoxOk 3
      ⟨286, 287, 64, 44, 17, 5, true⟩ = true := by
  decide +kernel
theorem pcp104_od3_s0_22 :
    pcp104_odBoxOk 3
      ⟨574, 575, 128, 44, 15, 4, true⟩ = true := by
  decide +kernel
theorem pcp104_od3_s0_23 :
    pcp104_odBoxOk 3
      ⟨575, 576, 128, 44, 15, 4, true⟩ = true := by
  decide +kernel
def pcp104_od3_s0_boxes : List OddFastBox :=
  [⟨128, 129, 32, 44, 13, 1, true⟩, ⟨129, 130, 32, 44, 13, 1, true⟩,
   ⟨130, 131, 32, 44, 13, 1, true⟩, ⟨131, 132, 32, 44, 13, 1, true⟩,
   ⟨132, 133, 32, 44, 13, 1, true⟩, ⟨133, 134, 32, 44, 14, 1, true⟩,
   ⟨134, 135, 32, 44, 14, 1, true⟩, ⟨135, 136, 32, 44, 15, 1, true⟩,
   ⟨136, 137, 32, 44, 14, 4, true⟩, ⟨274, 275, 64, 44, 14, 1, true⟩,
   ⟨275, 276, 64, 44, 14, 1, true⟩, ⟨276, 277, 64, 44, 14, 1, true⟩,
   ⟨277, 278, 64, 44, 15, 1, true⟩, ⟨278, 279, 64, 44, 16, 1, true⟩,
   ⟨279, 280, 64, 44, 14, 4, true⟩, ⟨280, 281, 64, 44, 14, 4, true⟩,
   ⟨281, 282, 64, 44, 14, 4, true⟩, ⟨282, 283, 64, 44, 15, 4, true⟩,
   ⟨283, 284, 64, 44, 16, 4, true⟩, ⟨284, 285, 64, 44, 16, 5, true⟩,
   ⟨285, 286, 64, 44, 16, 5, true⟩, ⟨286, 287, 64, 44, 17, 5, true⟩,
   ⟨574, 575, 128, 44, 15, 4, true⟩, ⟨575, 576, 128, 44, 15, 4, true⟩]
theorem pcp104_od3_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp104_pPos pcp104_pNeg pcp104_pPosCol pcp104_pNegCol
      4096 4108 10785 10830 8000 3 48 1 576 128 128 32 pcp104_od3_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp104_od3_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp104_od3_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp104_od3_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp104_od3_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp104_od3_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp104_od3_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp104_od3_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp104_od3_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp104_od3_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp104_od3_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp104_od3_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp104_od3_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp104_od3_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp104_od3_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp104_od3_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp104_od3_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp104_od3_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp104_od3_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp104_od3_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp104_od3_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp104_od3_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp104_od3_s0_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp104_od3_s0_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp104_od3_s0_23 <|
  checkOddSegFast_nil (by decide)

theorem pcp104_od3_s0 :
    OnRect 4096 4108 10785 10830 8000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp104_alpha 48 1 3
        128 32 576 128) :=
  pcp104_oddSeg 3 128 32 (by decide) 576 128 (by decide)
    pcp104_od3_s0_boxes rfl pcp104_od3_s0_ok

theorem pcp104_od3_s1_0 :
    pcp104_odBoxOk 3
      ⟨1188, 1189, 256, 50, 17, 2, false⟩ = true := by
  decide +kernel
theorem pcp104_od3_s1_1 :
    pcp104_odBoxOk 3
      ⟨1189, 1190, 256, 50, 17, 2, false⟩ = true := by
  decide +kernel
theorem pcp104_od3_s1_2 :
    pcp104_odBoxOk 3
      ⟨1190, 1191, 256, 50, 18, 1, false⟩ = true := by
  decide +kernel
theorem pcp104_od3_s1_3 :
    pcp104_odBoxOk 3
      ⟨1191, 1192, 256, 50, 17, 1, false⟩ = true := by
  decide +kernel
theorem pcp104_od3_s1_4 :
    pcp104_odBoxOk 3
      ⟨1192, 1193, 256, 50, 17, 1, false⟩ = true := by
  decide +kernel
theorem pcp104_od3_s1_5 :
    pcp104_odBoxOk 3
      ⟨1193, 1194, 256, 50, 16, 1, false⟩ = true := by
  decide +kernel
theorem pcp104_od3_s1_6 :
    pcp104_odBoxOk 3
      ⟨1194, 1195, 256, 50, 16, 1, false⟩ = true := by
  decide +kernel
theorem pcp104_od3_s1_7 :
    pcp104_odBoxOk 3
      ⟨1195, 1197, 256, 44, 17, 2, false⟩ = true := by
  decide +kernel
theorem pcp104_od3_s1_8 :
    pcp104_odBoxOk 3
      ⟨1197, 1199, 256, 44, 16, 2, false⟩ = true := by
  decide +kernel
theorem pcp104_od3_s1_9 :
    pcp104_odBoxOk 3
      ⟨1199, 1201, 256, 44, 17, 1, false⟩ = true := by
  decide +kernel
theorem pcp104_od3_s1_10 :
    pcp104_odBoxOk 3
      ⟨1201, 1203, 256, 44, 16, 1, false⟩ = true := by
  decide +kernel
theorem pcp104_od3_s1_11 :
    pcp104_odBoxOk 3
      ⟨1203, 1205, 256, 44, 16, 1, false⟩ = true := by
  decide +kernel
theorem pcp104_od3_s1_12 :
    pcp104_odBoxOk 3
      ⟨1205, 1207, 256, 44, 16, 1, false⟩ = true := by
  decide +kernel
theorem pcp104_od3_s1_13 :
    pcp104_odBoxOk 3
      ⟨1207, 1209, 256, 44, 16, 1, false⟩ = true := by
  decide +kernel
theorem pcp104_od3_s1_14 :
    pcp104_odBoxOk 3
      ⟨1209, 1211, 256, 44, 16, 1, false⟩ = true := by
  decide +kernel
theorem pcp104_od3_s1_15 :
    pcp104_odBoxOk 3
      ⟨1211, 1213, 256, 44, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp104_od3_s1_16 :
    pcp104_odBoxOk 3
      ⟨1213, 1215, 256, 44, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp104_od3_s1_17 :
    pcp104_odBoxOk 3
      ⟨1215, 1217, 256, 44, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp104_od3_s1_18 :
    pcp104_odBoxOk 3
      ⟨1217, 1219, 256, 44, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp104_od3_s1_19 :
    pcp104_odBoxOk 3
      ⟨1219, 1221, 256, 44, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp104_od3_s1_20 :
    pcp104_odBoxOk 3
      ⟨1221, 1223, 256, 44, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp104_od3_s1_21 :
    pcp104_odBoxOk 3
      ⟨1223, 1225, 256, 44, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp104_od3_s1_22 :
    pcp104_odBoxOk 3
      ⟨1225, 1227, 256, 44, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp104_od3_s1_23 :
    pcp104_odBoxOk 3
      ⟨1227, 1229, 256, 44, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp104_od3_s1_24 :
    pcp104_odBoxOk 3
      ⟨1229, 1231, 256, 44, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp104_od3_s1_25 :
    pcp104_odBoxOk 3
      ⟨1231, 1233, 256, 44, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp104_od3_s1_26 :
    pcp104_odBoxOk 3
      ⟨1233, 1235, 256, 44, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp104_od3_s1_27 :
    pcp104_odBoxOk 3
      ⟨1235, 1237, 256, 44, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp104_od3_s1_28 :
    pcp104_odBoxOk 3
      ⟨1237, 1239, 256, 44, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp104_od3_s1_29 :
    pcp104_odBoxOk 3
      ⟨1239, 1241, 256, 44, 16, 1, false⟩ = true := by
  decide +kernel
theorem pcp104_od3_s1_30 :
    pcp104_odBoxOk 3
      ⟨1241, 1243, 256, 44, 16, 1, false⟩ = true := by
  decide +kernel
theorem pcp104_od3_s1_31 :
    pcp104_odBoxOk 3
      ⟨1243, 1245, 256, 44, 17, 1, false⟩ = true := by
  decide +kernel
theorem pcp104_od3_s1_32 :
    pcp104_odBoxOk 3
      ⟨1245, 1247, 256, 44, 16, 2, false⟩ = true := by
  decide +kernel
theorem pcp104_od3_s1_33 :
    pcp104_odBoxOk 3
      ⟨1247, 1249, 256, 44, 17, 2, false⟩ = true := by
  decide +kernel
theorem pcp104_od3_s1_34 :
    pcp104_odBoxOk 3
      ⟨1249, 1250, 256, 50, 18, 1, false⟩ = true := by
  decide +kernel
theorem pcp104_od3_s1_35 :
    pcp104_odBoxOk 3
      ⟨1250, 1251, 256, 50, 16, 2, false⟩ = true := by
  decide +kernel
theorem pcp104_od3_s1_36 :
    pcp104_odBoxOk 3
      ⟨1251, 1252, 256, 50, 16, 2, false⟩ = true := by
  decide +kernel
theorem pcp104_od3_s1_37 :
    pcp104_odBoxOk 3
      ⟨1252, 1253, 256, 50, 17, 2, false⟩ = true := by
  decide +kernel
theorem pcp104_od3_s1_38 :
    pcp104_odBoxOk 3
      ⟨2506, 2507, 512, 50, 17, 2, false⟩ = true := by
  decide +kernel
theorem pcp104_od3_s1_39 :
    pcp104_odBoxOk 3
      ⟨2507, 2508, 512, 50, 17, 2, false⟩ = true := by
  decide +kernel
theorem pcp104_od3_s1_40 :
    pcp104_odBoxOk 3
      ⟨2508, 2509, 512, 50, 18, 2, false⟩ = true := by
  decide +kernel
theorem pcp104_od3_s1_41 :
    pcp104_odBoxOk 3
      ⟨5018, 5019, 1024, 50, 18, 2, false⟩ = true := by
  decide +kernel
theorem pcp104_od3_s1_42 :
    pcp104_odBoxOk 3
      ⟨5019, 5020, 1024, 50, 18, 2, false⟩ = true := by
  decide +kernel
theorem pcp104_od3_s1_43 :
    pcp104_odBoxOk 3
      ⟨5020, 5021, 1024, 50, 19, 2, false⟩ = true := by
  decide +kernel
def pcp104_od3_s1_boxes : List OddFastBox :=
  [⟨1188, 1189, 256, 50, 17, 2, false⟩, ⟨1189, 1190, 256, 50, 17, 2, false⟩,
   ⟨1190, 1191, 256, 50, 18, 1, false⟩, ⟨1191, 1192, 256, 50, 17, 1, false⟩,
   ⟨1192, 1193, 256, 50, 17, 1, false⟩, ⟨1193, 1194, 256, 50, 16, 1, false⟩,
   ⟨1194, 1195, 256, 50, 16, 1, false⟩, ⟨1195, 1197, 256, 44, 17, 2, false⟩,
   ⟨1197, 1199, 256, 44, 16, 2, false⟩, ⟨1199, 1201, 256, 44, 17, 1, false⟩,
   ⟨1201, 1203, 256, 44, 16, 1, false⟩, ⟨1203, 1205, 256, 44, 16, 1, false⟩,
   ⟨1205, 1207, 256, 44, 16, 1, false⟩, ⟨1207, 1209, 256, 44, 16, 1, false⟩,
   ⟨1209, 1211, 256, 44, 16, 1, false⟩, ⟨1211, 1213, 256, 44, 15, 1, false⟩,
   ⟨1213, 1215, 256, 44, 15, 1, false⟩, ⟨1215, 1217, 256, 44, 15, 1, false⟩,
   ⟨1217, 1219, 256, 44, 15, 1, false⟩, ⟨1219, 1221, 256, 44, 15, 1, false⟩,
   ⟨1221, 1223, 256, 44, 15, 1, false⟩, ⟨1223, 1225, 256, 44, 15, 1, false⟩,
   ⟨1225, 1227, 256, 44, 15, 1, false⟩, ⟨1227, 1229, 256, 44, 15, 1, false⟩,
   ⟨1229, 1231, 256, 44, 15, 1, false⟩, ⟨1231, 1233, 256, 44, 15, 1, false⟩,
   ⟨1233, 1235, 256, 44, 15, 1, false⟩, ⟨1235, 1237, 256, 44, 15, 1, false⟩,
   ⟨1237, 1239, 256, 44, 15, 1, false⟩, ⟨1239, 1241, 256, 44, 16, 1, false⟩,
   ⟨1241, 1243, 256, 44, 16, 1, false⟩, ⟨1243, 1245, 256, 44, 17, 1, false⟩,
   ⟨1245, 1247, 256, 44, 16, 2, false⟩, ⟨1247, 1249, 256, 44, 17, 2, false⟩,
   ⟨1249, 1250, 256, 50, 18, 1, false⟩, ⟨1250, 1251, 256, 50, 16, 2, false⟩,
   ⟨1251, 1252, 256, 50, 16, 2, false⟩, ⟨1252, 1253, 256, 50, 17, 2, false⟩,
   ⟨2506, 2507, 512, 50, 17, 2, false⟩, ⟨2507, 2508, 512, 50, 17, 2, false⟩,
   ⟨2508, 2509, 512, 50, 18, 2, false⟩, ⟨5018, 5019, 1024, 50, 18, 2, false⟩,
   ⟨5019, 5020, 1024, 50, 18, 2, false⟩, ⟨5020, 5021, 1024, 50, 19, 2, false⟩]
theorem pcp104_od3_s1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp104_pPos pcp104_pNeg pcp104_pPosCol pcp104_pNegCol
      4096 4108 10785 10830 8000 3 48 1 5021 1024 1188 256 pcp104_od3_s1_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp104_od3_s1_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp104_od3_s1_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp104_od3_s1_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp104_od3_s1_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp104_od3_s1_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp104_od3_s1_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp104_od3_s1_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp104_od3_s1_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp104_od3_s1_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp104_od3_s1_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp104_od3_s1_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp104_od3_s1_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp104_od3_s1_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp104_od3_s1_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp104_od3_s1_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp104_od3_s1_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp104_od3_s1_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp104_od3_s1_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp104_od3_s1_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp104_od3_s1_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp104_od3_s1_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp104_od3_s1_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp104_od3_s1_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp104_od3_s1_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp104_od3_s1_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp104_od3_s1_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp104_od3_s1_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp104_od3_s1_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp104_od3_s1_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp104_od3_s1_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp104_od3_s1_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp104_od3_s1_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp104_od3_s1_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp104_od3_s1_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp104_od3_s1_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp104_od3_s1_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp104_od3_s1_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp104_od3_s1_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp104_od3_s1_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp104_od3_s1_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp104_od3_s1_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp104_od3_s1_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp104_od3_s1_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp104_od3_s1_43 <|
  checkOddSegFast_nil (by decide)

theorem pcp104_od3_s1 :
    OnRect 4096 4108 10785 10830 8000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp104_alpha 48 1 3
        1188 256 5021 1024) :=
  pcp104_oddSeg 3 1188 256 (by decide) 5021 1024 (by decide)
    pcp104_od3_s1_boxes rfl pcp104_od3_s1_ok

theorem pcp104_od3_s2_0 :
    pcp104_odBoxOk 3
      ⟨5165, 5167, 1024, 49, 16, 2, false⟩ = true := by
  decide +kernel
theorem pcp104_od3_s2_1 :
    pcp104_odBoxOk 3
      ⟨5167, 5171, 1024, 49, 16, 2, false⟩ = true := by
  decide +kernel
theorem pcp104_od3_s2_2 :
    pcp104_odBoxOk 3
      ⟨5171, 5179, 1024, 43, 16, 2, false⟩ = true := by
  decide +kernel
theorem pcp104_od3_s2_3 :
    pcp104_odBoxOk 3
      ⟨5179, 5187, 1024, 43, 17, 1, false⟩ = true := by
  decide +kernel
theorem pcp104_od3_s2_4 :
    pcp104_odBoxOk 3
      ⟨5187, 5195, 1024, 43, 16, 1, false⟩ = true := by
  decide +kernel
theorem pcp104_od3_s2_5 :
    pcp104_odBoxOk 3
      ⟨5195, 5203, 1024, 43, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp104_od3_s2_6 :
    pcp104_odBoxOk 3
      ⟨5203, 5219, 1024, 43, 16, 2, false⟩ = true := by
  decide +kernel
theorem pcp104_od3_s2_7 :
    pcp104_odBoxOk 3
      ⟨5219, 5235, 1024, 43, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp104_od3_s2_8 :
    pcp104_odBoxOk 3
      ⟨5235, 5251, 1024, 43, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp104_od3_s2_9 :
    pcp104_odBoxOk 3
      ⟨5251, 5267, 1024, 43, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp104_od3_s2_10 :
    pcp104_odBoxOk 3
      ⟨5267, 5283, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp104_od3_s2_11 :
    pcp104_odBoxOk 3
      ⟨5283, 5299, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp104_od3_s2_12 :
    pcp104_odBoxOk 3
      ⟨5299, 5315, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp104_od3_s2_13 :
    pcp104_odBoxOk 3
      ⟨5315, 5347, 1024, 43, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp104_od3_s2_14 :
    pcp104_odBoxOk 3
      ⟨5347, 5379, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp104_od3_s2_15 :
    pcp104_odBoxOk 3
      ⟨5379, 5411, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp104_od3_s2_16 :
    pcp104_odBoxOk 3
      ⟨5411, 5443, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp104_od3_s2_17 :
    pcp104_odBoxOk 3
      ⟨5443, 5475, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp104_od3_s2_18 :
    pcp104_odBoxOk 3
      ⟨5475, 5507, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp104_od3_s2_19 :
    pcp104_odBoxOk 3
      ⟨5507, 5539, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp104_od3_s2_20 :
    pcp104_odBoxOk 3
      ⟨5539, 5603, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp104_od3_s2_21 :
    pcp104_odBoxOk 3
      ⟨5603, 5667, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp104_od3_s2_22 :
    pcp104_odBoxOk 3
      ⟨5667, 5731, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp104_od3_s2_23 :
    pcp104_odBoxOk 3
      ⟨5731, 5795, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp104_od3_s2_24 :
    pcp104_odBoxOk 3
      ⟨5795, 5859, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp104_od3_s2_25 :
    pcp104_odBoxOk 3
      ⟨5859, 5923, 1024, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp104_od3_s2_26 :
    pcp104_odBoxOk 3
      ⟨5923, 5987, 1024, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp104_od3_s2_27 :
    pcp104_odBoxOk 3
      ⟨5987, 6115, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp104_od3_s2_28 :
    pcp104_odBoxOk 3
      ⟨6115, 6243, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp104_od3_s2_29 :
    pcp104_odBoxOk 3
      ⟨6243, 6371, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp104_od3_s2_30 :
    pcp104_odBoxOk 3
      ⟨6371, 6499, 1024, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp104_od3_s2_31 :
    pcp104_odBoxOk 3
      ⟨6499, 6627, 1024, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp104_od3_s2_32 :
    pcp104_odBoxOk 3
      ⟨6627, 6755, 1024, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp104_od3_s2_33 :
    pcp104_odBoxOk 3
      ⟨6755, 6883, 1024, 42, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp104_od3_s2_34 :
    pcp104_odBoxOk 3
      ⟨6883, 7139, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp104_od3_s2_35 :
    pcp104_odBoxOk 3
      ⟨7139, 7395, 1024, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp104_od3_s2_36 :
    pcp104_odBoxOk 3
      ⟨7395, 7651, 1024, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp104_od3_s2_37 :
    pcp104_odBoxOk 3
      ⟨7651, 7907, 1024, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp104_od3_s2_38 :
    pcp104_odBoxOk 3
      ⟨7907, 8163, 1024, 41, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp104_od3_s2_39 :
    pcp104_odBoxOk 3
      ⟨8163, 8419, 1024, 41, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp104_od3_s2_40 :
    pcp104_odBoxOk 3
      ⟨8419, 8675, 1024, 40, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp104_od3_s2_41 :
    pcp104_odBoxOk 3
      ⟨8675, 8931, 1024, 40, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp104_od3_s2_42 :
    pcp104_odBoxOk 3
      ⟨8931, 9443, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp104_od3_s2_43 :
    pcp104_odBoxOk 3
      ⟨9443, 9955, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp104_od3_s2_44 :
    pcp104_odBoxOk 3
      ⟨9955, 10467, 1024, 39, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp104_od3_s2_45 :
    pcp104_odBoxOk 3
      ⟨10467, 10979, 1024, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp104_od3_s2_46 :
    pcp104_odBoxOk 3
      ⟨10979, 11491, 1024, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp104_od3_s2_47 :
    pcp104_odBoxOk 3
      ⟨11491, 12003, 1024, 37, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp104_od3_s2_48 :
    pcp104_odBoxOk 3
      ⟨12003, 12515, 1024, 37, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp104_od3_s2_49 :
    pcp104_odBoxOk 3
      ⟨12515, 13027, 1024, 36, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp104_od3_s2_50 :
    pcp104_odBoxOk 3
      ⟨13027, 14051, 1024, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp104_od3_s2_51 :
    pcp104_odBoxOk 3
      ⟨14051, 15075, 1024, 35, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp104_od3_s2_52 :
    pcp104_odBoxOk 3
      ⟨15075, 16099, 1024, 34, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp104_od3_s2_53 :
    pcp104_odBoxOk 3
      ⟨16099, 17123, 1024, 33, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp104_od3_s2_54 :
    pcp104_odBoxOk 3
      ⟨17123, 18147, 1024, 32, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp104_od3_s2_55 :
    pcp104_odBoxOk 3
      ⟨18147, 19171, 1024, 31, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp104_od3_s2_56 :
    pcp104_odBoxOk 3
      ⟨19171, 20195, 1024, 30, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp104_od3_s2_57 :
    pcp104_odBoxOk 3
      ⟨20195, 21219, 1024, 29, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp104_od3_s2_58 :
    pcp104_odBoxOk 3
      ⟨21219, 23267, 1024, 28, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp104_od3_s2_59 :
    pcp104_odBoxOk 3
      ⟨23267, 25315, 1024, 26, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp104_od3_s2_60 :
    pcp104_odBoxOk 3
      ⟨25315, 27363, 1024, 24, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp104_od3_s2_61 :
    pcp104_odBoxOk 3
      ⟨27363, 29411, 1024, 22, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp104_od3_s2_62 :
    pcp104_odBoxOk 3
      ⟨29411, 31459, 1024, 20, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp104_od3_s2_63 :
    pcp104_odBoxOk 3
      ⟨31459, 33507, 1024, 18, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp104_od3_s2_64 :
    pcp104_odBoxOk 3
      ⟨33507, 35555, 1024, 16, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp104_od3_s2_65 :
    pcp104_odBoxOk 3
      ⟨35555, 37603, 1024, 14, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp104_od3_s2_66 :
    pcp104_odBoxOk 3
      ⟨37603, 41699, 1024, 12, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp104_od3_s2_67 :
    pcp104_odBoxOk 3
      ⟨41699, 45795, 1024, 8, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp104_od3_s2_68 :
    pcp104_odBoxOk 3
      ⟨45795, 49152, 1024, 4, 4, 0, false⟩ = true := by
  decide +kernel
def pcp104_od3_s2_boxes : List OddFastBox :=
  [⟨5165, 5167, 1024, 49, 16, 2, false⟩, ⟨5167, 5171, 1024, 49, 16, 2, false⟩,
   ⟨5171, 5179, 1024, 43, 16, 2, false⟩, ⟨5179, 5187, 1024, 43, 17, 1, false⟩,
   ⟨5187, 5195, 1024, 43, 16, 1, false⟩, ⟨5195, 5203, 1024, 43, 15, 1, false⟩,
   ⟨5203, 5219, 1024, 43, 16, 2, false⟩, ⟨5219, 5235, 1024, 43, 15, 1, false⟩,
   ⟨5235, 5251, 1024, 43, 14, 1, false⟩, ⟨5251, 5267, 1024, 43, 14, 1, false⟩,
   ⟨5267, 5283, 1024, 43, 13, 1, false⟩, ⟨5283, 5299, 1024, 43, 13, 1, false⟩,
   ⟨5299, 5315, 1024, 43, 13, 1, false⟩, ⟨5315, 5347, 1024, 43, 14, 1, false⟩,
   ⟨5347, 5379, 1024, 43, 13, 1, false⟩, ⟨5379, 5411, 1024, 43, 12, 1, false⟩,
   ⟨5411, 5443, 1024, 43, 12, 1, false⟩, ⟨5443, 5475, 1024, 43, 12, 1, false⟩,
   ⟨5475, 5507, 1024, 43, 11, 1, false⟩, ⟨5507, 5539, 1024, 43, 11, 1, false⟩,
   ⟨5539, 5603, 1024, 43, 13, 1, false⟩, ⟨5603, 5667, 1024, 43, 12, 1, false⟩,
   ⟨5667, 5731, 1024, 43, 11, 1, false⟩, ⟨5731, 5795, 1024, 43, 10, 1, false⟩,
   ⟨5795, 5859, 1024, 43, 10, 1, false⟩, ⟨5859, 5923, 1024, 43, 9, 1, false⟩,
   ⟨5923, 5987, 1024, 43, 9, 1, false⟩, ⟨5987, 6115, 1024, 43, 12, 1, false⟩,
   ⟨6115, 6243, 1024, 43, 10, 1, false⟩, ⟨6243, 6371, 1024, 42, 9, 1, false⟩,
   ⟨6371, 6499, 1024, 42, 8, 1, false⟩, ⟨6499, 6627, 1024, 42, 8, 1, false⟩,
   ⟨6627, 6755, 1024, 42, 8, 1, false⟩, ⟨6755, 6883, 1024, 42, 7, 1, false⟩,
   ⟨6883, 7139, 1024, 42, 10, 1, false⟩, ⟨7139, 7395, 1024, 42, 8, 1, false⟩,
   ⟨7395, 7651, 1024, 41, 7, 1, false⟩, ⟨7651, 7907, 1024, 41, 7, 1, false⟩,
   ⟨7907, 8163, 1024, 41, 6, 1, false⟩, ⟨8163, 8419, 1024, 41, 6, 1, false⟩,
   ⟨8419, 8675, 1024, 40, 6, 1, false⟩, ⟨8675, 8931, 1024, 40, 6, 1, false⟩,
   ⟨8931, 9443, 1024, 40, 8, 1, false⟩, ⟨9443, 9955, 1024, 39, 7, 1, false⟩,
   ⟨9955, 10467, 1024, 39, 6, 1, false⟩, ⟨10467, 10979, 1024, 38, 6, 1, false⟩,
   ⟨10979, 11491, 1024, 38, 6, 1, false⟩, ⟨11491, 12003, 1024, 37, 6, 0, false⟩,
   ⟨12003, 12515, 1024, 37, 6, 0, false⟩, ⟨12515, 13027, 1024, 36, 5, 0, false⟩,
   ⟨13027, 14051, 1024, 36, 7, 1, false⟩, ⟨14051, 15075, 1024, 35, 7, 0, false⟩,
   ⟨15075, 16099, 1024, 34, 6, 0, false⟩, ⟨16099, 17123, 1024, 33, 6, 0, false⟩,
   ⟨17123, 18147, 1024, 32, 5, 0, false⟩, ⟨18147, 19171, 1024, 31, 5, 0, false⟩,
   ⟨19171, 20195, 1024, 30, 4, 0, false⟩, ⟨20195, 21219, 1024, 29, 4, 0, false⟩,
   ⟨21219, 23267, 1024, 28, 7, 0, false⟩, ⟨23267, 25315, 1024, 26, 6, 0, false⟩,
   ⟨25315, 27363, 1024, 24, 5, 0, false⟩, ⟨27363, 29411, 1024, 22, 5, 0, false⟩,
   ⟨29411, 31459, 1024, 20, 5, 0, false⟩, ⟨31459, 33507, 1024, 18, 4, 0, false⟩,
   ⟨33507, 35555, 1024, 16, 4, 0, false⟩, ⟨35555, 37603, 1024, 14, 4, 0, false⟩,
   ⟨37603, 41699, 1024, 12, 6, 0, false⟩, ⟨41699, 45795, 1024, 8, 5, 0, false⟩,
   ⟨45795, 49152, 1024, 4, 4, 0, false⟩]
theorem pcp104_od3_s2_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp104_pPos pcp104_pNeg pcp104_pPosCol pcp104_pNegCol
      4096 4108 10785 10830 8000 3 48 1 49152 1024 5165 1024 pcp104_od3_s2_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp104_od3_s2_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp104_od3_s2_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp104_od3_s2_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp104_od3_s2_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp104_od3_s2_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp104_od3_s2_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp104_od3_s2_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp104_od3_s2_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp104_od3_s2_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp104_od3_s2_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp104_od3_s2_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp104_od3_s2_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp104_od3_s2_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp104_od3_s2_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp104_od3_s2_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp104_od3_s2_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp104_od3_s2_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp104_od3_s2_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp104_od3_s2_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp104_od3_s2_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp104_od3_s2_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp104_od3_s2_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp104_od3_s2_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp104_od3_s2_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp104_od3_s2_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp104_od3_s2_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp104_od3_s2_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp104_od3_s2_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp104_od3_s2_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp104_od3_s2_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp104_od3_s2_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp104_od3_s2_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp104_od3_s2_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp104_od3_s2_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp104_od3_s2_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp104_od3_s2_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp104_od3_s2_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp104_od3_s2_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp104_od3_s2_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp104_od3_s2_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp104_od3_s2_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp104_od3_s2_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp104_od3_s2_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp104_od3_s2_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp104_od3_s2_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp104_od3_s2_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp104_od3_s2_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp104_od3_s2_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp104_od3_s2_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp104_od3_s2_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp104_od3_s2_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp104_od3_s2_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp104_od3_s2_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp104_od3_s2_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp104_od3_s2_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp104_od3_s2_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp104_od3_s2_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp104_od3_s2_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp104_od3_s2_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp104_od3_s2_59 <|
  checkOddSegFast_cons (by decide) (by decide) pcp104_od3_s2_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp104_od3_s2_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp104_od3_s2_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp104_od3_s2_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp104_od3_s2_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp104_od3_s2_65 <|
  checkOddSegFast_cons (by decide) (by decide) pcp104_od3_s2_66 <|
  checkOddSegFast_cons (by decide) (by decide) pcp104_od3_s2_67 <|
  checkOddSegFast_cons (by decide) (by decide) pcp104_od3_s2_68 <|
  checkOddSegFast_nil (by decide)

theorem pcp104_od3_s2 :
    OnRect 4096 4108 10785 10830 8000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp104_alpha 48 1 3
        5165 1024 49152 1024) :=
  pcp104_oddSeg 3 5165 1024 (by decide) 49152 1024 (by decide)
    pcp104_od3_s2_boxes rfl pcp104_od3_s2_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
