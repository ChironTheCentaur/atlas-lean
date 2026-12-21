/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP021Core

/-!
# Parent Odd Continuum Chunk 7 for `[103/200,517/1000]x[1377/1000,2759/2000]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp021_od7_s0_0 :
    pcp021_odBoxOk 7
      ⟨128, 129, 16, 40, 8, 1, true⟩ = true := by
  decide +kernel
theorem pcp021_od7_s0_1 :
    pcp021_odBoxOk 7
      ⟨129, 130, 16, 40, 8, 1, true⟩ = true := by
  decide +kernel
theorem pcp021_od7_s0_2 :
    pcp021_odBoxOk 7
      ⟨130, 131, 16, 40, 8, 1, true⟩ = true := by
  decide +kernel
theorem pcp021_od7_s0_3 :
    pcp021_odBoxOk 7
      ⟨131, 132, 16, 40, 8, 1, true⟩ = true := by
  decide +kernel
theorem pcp021_od7_s0_4 :
    pcp021_odBoxOk 7
      ⟨132, 133, 16, 40, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp021_od7_s0_5 :
    pcp021_odBoxOk 7
      ⟨133, 134, 16, 40, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp021_od7_s0_6 :
    pcp021_odBoxOk 7
      ⟨134, 135, 16, 40, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp021_od7_s0_7 :
    pcp021_odBoxOk 7
      ⟨135, 136, 16, 40, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp021_od7_s0_8 :
    pcp021_odBoxOk 7
      ⟨272, 273, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od7_s0_9 :
    pcp021_odBoxOk 7
      ⟨273, 274, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od7_s0_10 :
    pcp021_odBoxOk 7
      ⟨274, 275, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od7_s0_11 :
    pcp021_odBoxOk 7
      ⟨275, 276, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od7_s0_12 :
    pcp021_odBoxOk 7
      ⟨276, 277, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od7_s0_13 :
    pcp021_odBoxOk 7
      ⟨277, 278, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od7_s0_14 :
    pcp021_odBoxOk 7
      ⟨278, 279, 32, 40, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od7_s0_15 :
    pcp021_odBoxOk 7
      ⟨279, 280, 32, 40, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od7_s0_16 :
    pcp021_odBoxOk 7
      ⟨560, 561, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od7_s0_17 :
    pcp021_odBoxOk 7
      ⟨561, 562, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od7_s0_18 :
    pcp021_odBoxOk 7
      ⟨562, 563, 64, 40, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od7_s0_19 :
    pcp021_odBoxOk 7
      ⟨1126, 1127, 128, 40, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od7_s0_20 :
    pcp021_odBoxOk 7
      ⟨1127, 1128, 128, 40, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od7_s0_21 :
    pcp021_odBoxOk 7
      ⟨1128, 1129, 128, 40, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od7_s0_22 :
    pcp021_odBoxOk 7
      ⟨2258, 2259, 256, 46, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od7_s0_23 :
    pcp021_odBoxOk 7
      ⟨2259, 2260, 256, 46, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od7_s0_24 :
    pcp021_odBoxOk 7
      ⟨4520, 4521, 512, 46, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od7_s0_25 :
    pcp021_odBoxOk 7
      ⟨4521, 4522, 512, 46, 15, 2, false⟩ = true := by
  decide +kernel
theorem pcp021_od7_s0_26 :
    pcp021_odBoxOk 7
      ⟨9044, 9045, 1024, 46, 16, 2, false⟩ = true := by
  decide +kernel
def pcp021_od7_s0_boxes : List OddFastBox :=
  [⟨128, 129, 16, 40, 8, 1, true⟩, ⟨129, 130, 16, 40, 8, 1, true⟩, ⟨130, 131, 16, 40, 8, 1, true⟩,
   ⟨131, 132, 16, 40, 8, 1, true⟩, ⟨132, 133, 16, 40, 9, 1, true⟩, ⟨133, 134, 16, 40, 9, 1, true⟩,
   ⟨134, 135, 16, 40, 9, 1, true⟩, ⟨135, 136, 16, 40, 10, 1, true⟩,
   ⟨272, 273, 32, 40, 9, 1, false⟩, ⟨273, 274, 32, 40, 9, 1, false⟩,
   ⟨274, 275, 32, 40, 9, 1, false⟩, ⟨275, 276, 32, 40, 9, 1, false⟩,
   ⟨276, 277, 32, 40, 10, 1, false⟩, ⟨277, 278, 32, 40, 10, 1, false⟩,
   ⟨278, 279, 32, 40, 11, 1, false⟩, ⟨279, 280, 32, 40, 13, 1, false⟩,
   ⟨560, 561, 64, 40, 11, 1, false⟩, ⟨561, 562, 64, 40, 11, 1, false⟩,
   ⟨562, 563, 64, 40, 12, 1, false⟩, ⟨1126, 1127, 128, 40, 12, 1, false⟩,
   ⟨1127, 1128, 128, 40, 12, 1, false⟩, ⟨1128, 1129, 128, 40, 14, 1, false⟩,
   ⟨2258, 2259, 256, 46, 14, 1, false⟩, ⟨2259, 2260, 256, 46, 15, 1, false⟩,
   ⟨4520, 4521, 512, 46, 15, 1, false⟩, ⟨4521, 4522, 512, 46, 15, 2, false⟩,
   ⟨9044, 9045, 1024, 46, 16, 2, false⟩]
theorem pcp021_od7_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp021_pPos pcp021_pNeg pcp021_pPosCol pcp021_pNegCol
      1030 1034 2754 2759 2000 7 48 1 9045 1024 128 16 pcp021_od7_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp021_od7_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od7_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od7_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od7_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od7_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od7_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od7_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od7_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od7_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od7_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od7_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od7_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od7_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od7_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od7_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od7_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od7_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od7_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od7_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od7_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od7_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od7_s0_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od7_s0_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od7_s0_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od7_s0_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od7_s0_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od7_s0_26 <|
  checkOddSegFast_nil (by decide)

theorem pcp021_od7_s0 :
    OnRect 1030 1034 2754 2759 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp021_alpha 48 1 7
        128 16 9045 1024) :=
  pcp021_oddSeg 7 128 16 (by decide) 9045 1024 (by decide)
    pcp021_od7_s0_boxes rfl pcp021_od7_s0_ok

theorem pcp021_od7_s1_0 :
    pcp021_odBoxOk 7
      ⟨9061, 9063, 1024, 46, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od7_s1_1 :
    pcp021_odBoxOk 7
      ⟨9063, 9067, 1024, 46, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od7_s1_2 :
    pcp021_odBoxOk 7
      ⟨9067, 9075, 1024, 40, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od7_s1_3 :
    pcp021_odBoxOk 7
      ⟨9075, 9083, 1024, 40, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od7_s1_4 :
    pcp021_odBoxOk 7
      ⟨9083, 9099, 1024, 40, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od7_s1_5 :
    pcp021_odBoxOk 7
      ⟨9099, 9115, 1024, 40, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od7_s1_6 :
    pcp021_odBoxOk 7
      ⟨9115, 9131, 1024, 40, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od7_s1_7 :
    pcp021_odBoxOk 7
      ⟨9131, 9163, 1024, 40, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od7_s1_8 :
    pcp021_odBoxOk 7
      ⟨9163, 9195, 1024, 40, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od7_s1_9 :
    pcp021_odBoxOk 7
      ⟨9195, 9227, 1024, 40, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od7_s1_10 :
    pcp021_odBoxOk 7
      ⟨9227, 9259, 1024, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od7_s1_11 :
    pcp021_odBoxOk 7
      ⟨9259, 9291, 1024, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od7_s1_12 :
    pcp021_odBoxOk 7
      ⟨9291, 9355, 1024, 39, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od7_s1_13 :
    pcp021_odBoxOk 7
      ⟨9355, 9419, 1024, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od7_s1_14 :
    pcp021_odBoxOk 7
      ⟨9419, 9483, 1024, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od7_s1_15 :
    pcp021_odBoxOk 7
      ⟨9483, 9547, 1024, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od7_s1_16 :
    pcp021_odBoxOk 7
      ⟨9547, 9611, 1024, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od7_s1_17 :
    pcp021_odBoxOk 7
      ⟨9611, 9675, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od7_s1_18 :
    pcp021_odBoxOk 7
      ⟨9675, 9803, 1024, 39, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od7_s1_19 :
    pcp021_odBoxOk 7
      ⟨9803, 9931, 1024, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od7_s1_20 :
    pcp021_odBoxOk 7
      ⟨9931, 10059, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od7_s1_21 :
    pcp021_odBoxOk 7
      ⟨10059, 10187, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od7_s1_22 :
    pcp021_odBoxOk 7
      ⟨10187, 10315, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od7_s1_23 :
    pcp021_odBoxOk 7
      ⟨10315, 10443, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od7_s1_24 :
    pcp021_odBoxOk 7
      ⟨10443, 10571, 1024, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od7_s1_25 :
    pcp021_odBoxOk 7
      ⟨10571, 10699, 1024, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od7_s1_26 :
    pcp021_odBoxOk 7
      ⟨10699, 10827, 1024, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od7_s1_27 :
    pcp021_odBoxOk 7
      ⟨10827, 11083, 1024, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od7_s1_28 :
    pcp021_odBoxOk 7
      ⟨11083, 11339, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od7_s1_29 :
    pcp021_odBoxOk 7
      ⟨11339, 11595, 1024, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od7_s1_30 :
    pcp021_odBoxOk 7
      ⟨11595, 11851, 1024, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od7_s1_31 :
    pcp021_odBoxOk 7
      ⟨11851, 12107, 1024, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od7_s1_32 :
    pcp021_odBoxOk 7
      ⟨12107, 12363, 1024, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od7_s1_33 :
    pcp021_odBoxOk 7
      ⟨12363, 12619, 1024, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od7_s1_34 :
    pcp021_odBoxOk 7
      ⟨12619, 12875, 1024, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od7_s1_35 :
    pcp021_odBoxOk 7
      ⟨12875, 13131, 1024, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od7_s1_36 :
    pcp021_odBoxOk 7
      ⟨13131, 13387, 1024, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od7_s1_37 :
    pcp021_odBoxOk 7
      ⟨13387, 13643, 1024, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od7_s1_38 :
    pcp021_odBoxOk 7
      ⟨13643, 13899, 1024, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od7_s1_39 :
    pcp021_odBoxOk 7
      ⟨13899, 14155, 1024, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od7_s1_40 :
    pcp021_odBoxOk 7
      ⟨14155, 14411, 1024, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od7_s1_41 :
    pcp021_odBoxOk 7
      ⟨14411, 14667, 1024, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od7_s1_42 :
    pcp021_odBoxOk 7
      ⟨14667, 14923, 1024, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od7_s1_43 :
    pcp021_odBoxOk 7
      ⟨14923, 15435, 1024, 34, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od7_s1_44 :
    pcp021_odBoxOk 7
      ⟨15435, 15947, 1024, 33, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od7_s1_45 :
    pcp021_odBoxOk 7
      ⟨15947, 16459, 1024, 33, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od7_s1_46 :
    pcp021_odBoxOk 7
      ⟨16459, 16971, 1024, 32, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od7_s1_47 :
    pcp021_odBoxOk 7
      ⟨16971, 17483, 1024, 32, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od7_s1_48 :
    pcp021_odBoxOk 7
      ⟨17483, 17995, 1024, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od7_s1_49 :
    pcp021_odBoxOk 7
      ⟨17995, 18507, 1024, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od7_s1_50 :
    pcp021_odBoxOk 7
      ⟨18507, 19019, 1024, 30, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od7_s1_51 :
    pcp021_odBoxOk 7
      ⟨19019, 19531, 1024, 30, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp021_od7_s1_52 :
    pcp021_odBoxOk 7
      ⟨19531, 20043, 1024, 29, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp021_od7_s1_53 :
    pcp021_odBoxOk 7
      ⟨20043, 20555, 1024, 29, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp021_od7_s1_54 :
    pcp021_odBoxOk 7
      ⟨20555, 21067, 1024, 28, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp021_od7_s1_55 :
    pcp021_odBoxOk 7
      ⟨21067, 21579, 1024, 28, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp021_od7_s1_56 :
    pcp021_odBoxOk 7
      ⟨21579, 22091, 1024, 27, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp021_od7_s1_57 :
    pcp021_odBoxOk 7
      ⟨22091, 22603, 1024, 27, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp021_od7_s1_58 :
    pcp021_odBoxOk 7
      ⟨22603, 23115, 1024, 26, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp021_od7_s1_59 :
    pcp021_odBoxOk 7
      ⟨23115, 23627, 1024, 26, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp021_od7_s1_60 :
    pcp021_odBoxOk 7
      ⟨23627, 24139, 1024, 25, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp021_od7_s1_61 :
    pcp021_odBoxOk 7
      ⟨24139, 25163, 1024, 25, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od7_s1_62 :
    pcp021_odBoxOk 7
      ⟨25163, 26187, 1024, 24, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp021_od7_s1_63 :
    pcp021_odBoxOk 7
      ⟨26187, 27211, 1024, 23, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp021_od7_s1_64 :
    pcp021_odBoxOk 7
      ⟨27211, 28235, 1024, 22, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp021_od7_s1_65 :
    pcp021_odBoxOk 7
      ⟨28235, 29259, 1024, 21, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp021_od7_s1_66 :
    pcp021_odBoxOk 7
      ⟨29259, 30283, 1024, 20, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp021_od7_s1_67 :
    pcp021_odBoxOk 7
      ⟨30283, 31307, 1024, 19, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp021_od7_s1_68 :
    pcp021_odBoxOk 7
      ⟨31307, 32331, 1024, 18, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp021_od7_s1_69 :
    pcp021_odBoxOk 7
      ⟨32331, 33355, 1024, 17, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp021_od7_s1_70 :
    pcp021_odBoxOk 7
      ⟨33355, 34379, 1024, 16, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp021_od7_s1_71 :
    pcp021_odBoxOk 7
      ⟨34379, 35403, 1024, 15, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp021_od7_s1_72 :
    pcp021_odBoxOk 7
      ⟨35403, 36427, 1024, 14, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp021_od7_s1_73 :
    pcp021_odBoxOk 7
      ⟨36427, 37451, 1024, 13, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp021_od7_s1_74 :
    pcp021_odBoxOk 7
      ⟨37451, 39499, 1024, 12, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp021_od7_s1_75 :
    pcp021_odBoxOk 7
      ⟨39499, 41547, 1024, 10, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp021_od7_s1_76 :
    pcp021_odBoxOk 7
      ⟨41547, 43595, 1024, 8, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp021_od7_s1_77 :
    pcp021_odBoxOk 7
      ⟨43595, 45643, 1024, 6, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp021_od7_s1_78 :
    pcp021_odBoxOk 7
      ⟨91286, 94795, 2048, 4, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp021_od7_s1_79 :
    pcp021_odBoxOk 7
      ⟨94795, 98304, 2048, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp021_od7_s1_boxes : List OddFastBox :=
  [⟨9061, 9063, 1024, 46, 13, 1, false⟩, ⟨9063, 9067, 1024, 46, 13, 1, false⟩,
   ⟨9067, 9075, 1024, 40, 13, 1, false⟩, ⟨9075, 9083, 1024, 40, 12, 1, false⟩,
   ⟨9083, 9099, 1024, 40, 13, 1, false⟩, ⟨9099, 9115, 1024, 40, 11, 1, false⟩,
   ⟨9115, 9131, 1024, 40, 11, 1, false⟩, ⟨9131, 9163, 1024, 40, 14, 1, false⟩,
   ⟨9163, 9195, 1024, 40, 10, 1, false⟩, ⟨9195, 9227, 1024, 40, 10, 1, false⟩,
   ⟨9227, 9259, 1024, 39, 9, 1, false⟩, ⟨9259, 9291, 1024, 39, 9, 1, false⟩,
   ⟨9291, 9355, 1024, 39, 11, 1, false⟩, ⟨9355, 9419, 1024, 39, 9, 1, false⟩,
   ⟨9419, 9483, 1024, 39, 9, 1, false⟩, ⟨9483, 9547, 1024, 39, 8, 1, false⟩,
   ⟨9547, 9611, 1024, 39, 8, 1, false⟩, ⟨9611, 9675, 1024, 39, 7, 1, false⟩,
   ⟨9675, 9803, 1024, 39, 11, 1, false⟩, ⟨9803, 9931, 1024, 39, 8, 1, false⟩,
   ⟨9931, 10059, 1024, 39, 7, 1, false⟩, ⟨10059, 10187, 1024, 39, 7, 1, false⟩,
   ⟨10187, 10315, 1024, 39, 7, 1, false⟩, ⟨10315, 10443, 1024, 38, 7, 1, false⟩,
   ⟨10443, 10571, 1024, 38, 6, 1, false⟩, ⟨10571, 10699, 1024, 38, 6, 1, false⟩,
   ⟨10699, 10827, 1024, 38, 6, 1, false⟩, ⟨10827, 11083, 1024, 38, 9, 1, false⟩,
   ⟨11083, 11339, 1024, 38, 7, 1, false⟩, ⟨11339, 11595, 1024, 37, 7, 1, false⟩,
   ⟨11595, 11851, 1024, 37, 6, 1, false⟩, ⟨11851, 12107, 1024, 37, 6, 1, false⟩,
   ⟨12107, 12363, 1024, 37, 6, 1, false⟩, ⟨12363, 12619, 1024, 36, 6, 1, false⟩,
   ⟨12619, 12875, 1024, 36, 5, 1, false⟩, ⟨12875, 13131, 1024, 36, 5, 1, false⟩,
   ⟨13131, 13387, 1024, 36, 5, 1, false⟩, ⟨13387, 13643, 1024, 35, 5, 1, false⟩,
   ⟨13643, 13899, 1024, 35, 5, 1, false⟩, ⟨13899, 14155, 1024, 35, 5, 1, false⟩,
   ⟨14155, 14411, 1024, 35, 5, 1, false⟩, ⟨14411, 14667, 1024, 34, 5, 1, false⟩,
   ⟨14667, 14923, 1024, 34, 5, 1, false⟩, ⟨14923, 15435, 1024, 34, 7, 1, false⟩,
   ⟨15435, 15947, 1024, 33, 7, 1, false⟩, ⟨15947, 16459, 1024, 33, 6, 1, false⟩,
   ⟨16459, 16971, 1024, 32, 6, 1, false⟩, ⟨16971, 17483, 1024, 32, 6, 1, false⟩,
   ⟨17483, 17995, 1024, 31, 5, 1, false⟩, ⟨17995, 18507, 1024, 31, 5, 1, false⟩,
   ⟨18507, 19019, 1024, 30, 5, 1, false⟩, ⟨19019, 19531, 1024, 30, 7, 0, false⟩,
   ⟨19531, 20043, 1024, 29, 6, 0, false⟩, ⟨20043, 20555, 1024, 29, 5, 0, false⟩,
   ⟨20555, 21067, 1024, 28, 5, 0, false⟩, ⟨21067, 21579, 1024, 28, 5, 0, false⟩,
   ⟨21579, 22091, 1024, 27, 5, 0, false⟩, ⟨22091, 22603, 1024, 27, 5, 0, false⟩,
   ⟨22603, 23115, 1024, 26, 5, 0, false⟩, ⟨23115, 23627, 1024, 26, 5, 0, false⟩,
   ⟨23627, 24139, 1024, 25, 4, 0, false⟩, ⟨24139, 25163, 1024, 25, 7, 1, false⟩,
   ⟨25163, 26187, 1024, 24, 7, 0, false⟩, ⟨26187, 27211, 1024, 23, 6, 0, false⟩,
   ⟨27211, 28235, 1024, 22, 5, 0, false⟩, ⟨28235, 29259, 1024, 21, 5, 0, false⟩,
   ⟨29259, 30283, 1024, 20, 5, 0, false⟩, ⟨30283, 31307, 1024, 19, 5, 0, false⟩,
   ⟨31307, 32331, 1024, 18, 5, 0, false⟩, ⟨32331, 33355, 1024, 17, 4, 0, false⟩,
   ⟨33355, 34379, 1024, 16, 4, 0, false⟩, ⟨34379, 35403, 1024, 15, 4, 0, false⟩,
   ⟨35403, 36427, 1024, 14, 4, 0, false⟩, ⟨36427, 37451, 1024, 13, 4, 0, false⟩,
   ⟨37451, 39499, 1024, 12, 7, 0, false⟩, ⟨39499, 41547, 1024, 10, 5, 0, false⟩,
   ⟨41547, 43595, 1024, 8, 5, 0, false⟩, ⟨43595, 45643, 1024, 6, 5, 0, false⟩,
   ⟨91286, 94795, 2048, 4, 3, 0, false⟩, ⟨94795, 98304, 2048, 2, 2, 0, false⟩]
theorem pcp021_od7_s1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp021_pPos pcp021_pNeg pcp021_pPosCol pcp021_pNegCol
      1030 1034 2754 2759 2000 7 48 1 98304 2048 9061 1024 pcp021_od7_s1_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp021_od7_s1_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od7_s1_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od7_s1_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od7_s1_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od7_s1_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od7_s1_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od7_s1_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od7_s1_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od7_s1_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od7_s1_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od7_s1_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od7_s1_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od7_s1_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od7_s1_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od7_s1_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od7_s1_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od7_s1_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od7_s1_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od7_s1_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od7_s1_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od7_s1_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od7_s1_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od7_s1_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od7_s1_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od7_s1_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od7_s1_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od7_s1_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od7_s1_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od7_s1_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od7_s1_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od7_s1_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od7_s1_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od7_s1_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od7_s1_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od7_s1_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od7_s1_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od7_s1_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od7_s1_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od7_s1_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od7_s1_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od7_s1_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od7_s1_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od7_s1_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od7_s1_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od7_s1_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od7_s1_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od7_s1_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od7_s1_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od7_s1_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od7_s1_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od7_s1_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od7_s1_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od7_s1_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od7_s1_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od7_s1_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od7_s1_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od7_s1_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od7_s1_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od7_s1_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od7_s1_59 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od7_s1_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od7_s1_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od7_s1_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od7_s1_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od7_s1_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od7_s1_65 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od7_s1_66 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od7_s1_67 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od7_s1_68 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od7_s1_69 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od7_s1_70 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od7_s1_71 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od7_s1_72 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od7_s1_73 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od7_s1_74 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od7_s1_75 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od7_s1_76 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od7_s1_77 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od7_s1_78 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od7_s1_79 <|
  checkOddSegFast_nil (by decide)

theorem pcp021_od7_s1 :
    OnRect 1030 1034 2754 2759 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp021_alpha 48 1 7
        9061 1024 98304 2048) :=
  pcp021_oddSeg 7 9061 1024 (by decide) 98304 2048 (by decide)
    pcp021_od7_s1_boxes rfl pcp021_od7_s1_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
