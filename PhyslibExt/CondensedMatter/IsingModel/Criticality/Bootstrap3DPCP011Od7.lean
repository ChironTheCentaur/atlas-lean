/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP011Core

/-!
# Parent Odd Continuum Chunk 7 for `[517/1000,324/625]x[2793/2000,559/400]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp011_od7_s0_0 :
    pcp011_odBoxOk 7
      ⟨128, 129, 16, 40, 8, 1, true⟩ = true := by
  decide +kernel
theorem pcp011_od7_s0_1 :
    pcp011_odBoxOk 7
      ⟨129, 130, 16, 40, 8, 1, true⟩ = true := by
  decide +kernel
theorem pcp011_od7_s0_2 :
    pcp011_odBoxOk 7
      ⟨130, 131, 16, 40, 8, 1, true⟩ = true := by
  decide +kernel
theorem pcp011_od7_s0_3 :
    pcp011_odBoxOk 7
      ⟨131, 132, 16, 40, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp011_od7_s0_4 :
    pcp011_odBoxOk 7
      ⟨132, 133, 16, 40, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp011_od7_s0_5 :
    pcp011_odBoxOk 7
      ⟨133, 134, 16, 40, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp011_od7_s0_6 :
    pcp011_odBoxOk 7
      ⟨134, 135, 16, 40, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp011_od7_s0_7 :
    pcp011_odBoxOk 7
      ⟨135, 136, 16, 40, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp011_od7_s0_8 :
    pcp011_odBoxOk 7
      ⟨272, 273, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od7_s0_9 :
    pcp011_odBoxOk 7
      ⟨273, 274, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od7_s0_10 :
    pcp011_odBoxOk 7
      ⟨274, 275, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od7_s0_11 :
    pcp011_odBoxOk 7
      ⟨275, 276, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od7_s0_12 :
    pcp011_odBoxOk 7
      ⟨276, 277, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od7_s0_13 :
    pcp011_odBoxOk 7
      ⟨277, 278, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od7_s0_14 :
    pcp011_odBoxOk 7
      ⟨278, 279, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od7_s0_15 :
    pcp011_odBoxOk 7
      ⟨279, 280, 32, 40, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od7_s0_16 :
    pcp011_odBoxOk 7
      ⟨280, 281, 32, 40, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od7_s0_17 :
    pcp011_odBoxOk 7
      ⟨562, 563, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od7_s0_18 :
    pcp011_odBoxOk 7
      ⟨563, 564, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od7_s0_19 :
    pcp011_odBoxOk 7
      ⟨564, 565, 64, 40, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od7_s0_20 :
    pcp011_odBoxOk 7
      ⟨565, 566, 64, 40, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od7_s0_21 :
    pcp011_odBoxOk 7
      ⟨1132, 1133, 128, 40, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od7_s0_22 :
    pcp011_odBoxOk 7
      ⟨1133, 1134, 128, 40, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od7_s0_23 :
    pcp011_odBoxOk 7
      ⟨1134, 1135, 128, 40, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od7_s0_24 :
    pcp011_odBoxOk 7
      ⟨2270, 2271, 256, 46, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od7_s0_25 :
    pcp011_odBoxOk 7
      ⟨2271, 2272, 256, 46, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od7_s0_26 :
    pcp011_odBoxOk 7
      ⟨2272, 2273, 256, 46, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od7_s0_27 :
    pcp011_odBoxOk 7
      ⟨4546, 4547, 512, 46, 17, 1, false⟩ = true := by
  decide +kernel
def pcp011_od7_s0_boxes : List OddFastBox :=
  [⟨128, 129, 16, 40, 8, 1, true⟩, ⟨129, 130, 16, 40, 8, 1, true⟩, ⟨130, 131, 16, 40, 8, 1, true⟩,
   ⟨131, 132, 16, 40, 9, 1, true⟩, ⟨132, 133, 16, 40, 9, 1, true⟩, ⟨133, 134, 16, 40, 9, 1, true⟩,
   ⟨134, 135, 16, 40, 9, 1, true⟩, ⟨135, 136, 16, 40, 10, 1, true⟩,
   ⟨272, 273, 32, 40, 9, 1, false⟩, ⟨273, 274, 32, 40, 9, 1, false⟩,
   ⟨274, 275, 32, 40, 9, 1, false⟩, ⟨275, 276, 32, 40, 10, 1, false⟩,
   ⟨276, 277, 32, 40, 10, 1, false⟩, ⟨277, 278, 32, 40, 10, 1, false⟩,
   ⟨278, 279, 32, 40, 10, 1, false⟩, ⟨279, 280, 32, 40, 11, 1, false⟩,
   ⟨280, 281, 32, 40, 14, 1, false⟩, ⟨562, 563, 64, 40, 11, 1, false⟩,
   ⟨563, 564, 64, 40, 11, 1, false⟩, ⟨564, 565, 64, 40, 12, 1, false⟩,
   ⟨565, 566, 64, 40, 13, 1, false⟩, ⟨1132, 1133, 128, 40, 12, 1, false⟩,
   ⟨1133, 1134, 128, 40, 12, 1, false⟩, ⟨1134, 1135, 128, 40, 13, 1, false⟩,
   ⟨2270, 2271, 256, 46, 13, 1, false⟩, ⟨2271, 2272, 256, 46, 14, 1, false⟩,
   ⟨2272, 2273, 256, 46, 15, 1, false⟩, ⟨4546, 4547, 512, 46, 17, 1, false⟩]
theorem pcp011_od7_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp011_pPos pcp011_pNeg pcp011_pPosCol pcp011_pNegCol
      5170 5184 13965 13975 10000 7 48 1 4547 512 128 16 pcp011_od7_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp011_od7_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od7_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od7_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od7_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od7_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od7_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od7_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od7_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od7_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od7_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od7_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od7_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od7_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od7_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od7_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od7_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od7_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od7_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od7_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od7_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od7_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od7_s0_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od7_s0_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od7_s0_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od7_s0_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od7_s0_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od7_s0_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od7_s0_27 <|
  checkOddSegFast_nil (by decide)

theorem pcp011_od7_s0 :
    OnRect 5170 5184 13965 13975 10000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp011_alpha 48 1 7
        128 16 4547 512) :=
  pcp011_oddSeg 7 128 16 (by decide) 4547 512 (by decide)
    pcp011_od7_s0_boxes rfl pcp011_od7_s0_ok

theorem pcp011_od7_s1_0 :
    pcp011_odBoxOk 7
      ⟨9110, 9111, 1024, 46, 19, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od7_s1_1 :
    pcp011_odBoxOk 7
      ⟨9111, 9113, 1024, 46, 16, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od7_s1_2 :
    pcp011_odBoxOk 7
      ⟨9113, 9117, 1024, 46, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od7_s1_3 :
    pcp011_odBoxOk 7
      ⟨9117, 9121, 1024, 46, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od7_s1_4 :
    pcp011_odBoxOk 7
      ⟨9121, 9129, 1024, 40, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od7_s1_5 :
    pcp011_odBoxOk 7
      ⟨9129, 9137, 1024, 40, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od7_s1_6 :
    pcp011_odBoxOk 7
      ⟨9137, 9145, 1024, 40, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od7_s1_7 :
    pcp011_odBoxOk 7
      ⟨9145, 9161, 1024, 40, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od7_s1_8 :
    pcp011_odBoxOk 7
      ⟨9161, 9177, 1024, 40, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od7_s1_9 :
    pcp011_odBoxOk 7
      ⟨9177, 9193, 1024, 40, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od7_s1_10 :
    pcp011_odBoxOk 7
      ⟨9193, 9209, 1024, 40, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od7_s1_11 :
    pcp011_odBoxOk 7
      ⟨9209, 9241, 1024, 40, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od7_s1_12 :
    pcp011_odBoxOk 7
      ⟨9241, 9273, 1024, 39, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od7_s1_13 :
    pcp011_odBoxOk 7
      ⟨9273, 9305, 1024, 39, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od7_s1_14 :
    pcp011_odBoxOk 7
      ⟨9305, 9337, 1024, 39, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od7_s1_15 :
    pcp011_odBoxOk 7
      ⟨9337, 9369, 1024, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od7_s1_16 :
    pcp011_odBoxOk 7
      ⟨9369, 9401, 1024, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od7_s1_17 :
    pcp011_odBoxOk 7
      ⟨9401, 9465, 1024, 39, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od7_s1_18 :
    pcp011_odBoxOk 7
      ⟨9465, 9529, 1024, 39, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od7_s1_19 :
    pcp011_odBoxOk 7
      ⟨9529, 9593, 1024, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od7_s1_20 :
    pcp011_odBoxOk 7
      ⟨9593, 9657, 1024, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od7_s1_21 :
    pcp011_odBoxOk 7
      ⟨9657, 9721, 1024, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od7_s1_22 :
    pcp011_odBoxOk 7
      ⟨9721, 9785, 1024, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od7_s1_23 :
    pcp011_odBoxOk 7
      ⟨9785, 9849, 1024, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od7_s1_24 :
    pcp011_odBoxOk 7
      ⟨9849, 9913, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od7_s1_25 :
    pcp011_odBoxOk 7
      ⟨9913, 9977, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od7_s1_26 :
    pcp011_odBoxOk 7
      ⟨9977, 10105, 1024, 39, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od7_s1_27 :
    pcp011_odBoxOk 7
      ⟨10105, 10233, 1024, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od7_s1_28 :
    pcp011_odBoxOk 7
      ⟨10233, 10361, 1024, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od7_s1_29 :
    pcp011_odBoxOk 7
      ⟨10361, 10489, 1024, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od7_s1_30 :
    pcp011_odBoxOk 7
      ⟨10489, 10617, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od7_s1_31 :
    pcp011_odBoxOk 7
      ⟨10617, 10745, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od7_s1_32 :
    pcp011_odBoxOk 7
      ⟨10745, 10873, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od7_s1_33 :
    pcp011_odBoxOk 7
      ⟨10873, 11001, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od7_s1_34 :
    pcp011_odBoxOk 7
      ⟨11001, 11129, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od7_s1_35 :
    pcp011_odBoxOk 7
      ⟨11129, 11257, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od7_s1_36 :
    pcp011_odBoxOk 7
      ⟨11257, 11385, 1024, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od7_s1_37 :
    pcp011_odBoxOk 7
      ⟨11385, 11513, 1024, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od7_s1_38 :
    pcp011_odBoxOk 7
      ⟨11513, 11641, 1024, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od7_s1_39 :
    pcp011_odBoxOk 7
      ⟨11641, 11769, 1024, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od7_s1_40 :
    pcp011_odBoxOk 7
      ⟨11769, 11897, 1024, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od7_s1_41 :
    pcp011_odBoxOk 7
      ⟨11897, 12025, 1024, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od7_s1_42 :
    pcp011_odBoxOk 7
      ⟨12025, 12281, 1024, 37, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od7_s1_43 :
    pcp011_odBoxOk 7
      ⟨12281, 12537, 1024, 37, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od7_s1_44 :
    pcp011_odBoxOk 7
      ⟨12537, 12793, 1024, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od7_s1_45 :
    pcp011_odBoxOk 7
      ⟨12793, 13049, 1024, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od7_s1_46 :
    pcp011_odBoxOk 7
      ⟨13049, 13305, 1024, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od7_s1_47 :
    pcp011_odBoxOk 7
      ⟨13305, 13561, 1024, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od7_s1_48 :
    pcp011_odBoxOk 7
      ⟨13561, 13817, 1024, 35, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od7_s1_49 :
    pcp011_odBoxOk 7
      ⟨13817, 14073, 1024, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od7_s1_50 :
    pcp011_odBoxOk 7
      ⟨14073, 14329, 1024, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od7_s1_51 :
    pcp011_odBoxOk 7
      ⟨14329, 14585, 1024, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od7_s1_52 :
    pcp011_odBoxOk 7
      ⟨14585, 14841, 1024, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od7_s1_53 :
    pcp011_odBoxOk 7
      ⟨14841, 15097, 1024, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od7_s1_54 :
    pcp011_odBoxOk 7
      ⟨15097, 15353, 1024, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od7_s1_55 :
    pcp011_odBoxOk 7
      ⟨15353, 15609, 1024, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od7_s1_56 :
    pcp011_odBoxOk 7
      ⟨15609, 15865, 1024, 33, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od7_s1_57 :
    pcp011_odBoxOk 7
      ⟨15865, 16121, 1024, 33, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od7_s1_58 :
    pcp011_odBoxOk 7
      ⟨16121, 16377, 1024, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od7_s1_59 :
    pcp011_odBoxOk 7
      ⟨16377, 16633, 1024, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od7_s1_60 :
    pcp011_odBoxOk 7
      ⟨16633, 16889, 1024, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od7_s1_61 :
    pcp011_odBoxOk 7
      ⟨16889, 17145, 1024, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od7_s1_62 :
    pcp011_odBoxOk 7
      ⟨17145, 17401, 1024, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od7_s1_63 :
    pcp011_odBoxOk 7
      ⟨17401, 17657, 1024, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od7_s1_64 :
    pcp011_odBoxOk 7
      ⟨17657, 17913, 1024, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od7_s1_65 :
    pcp011_odBoxOk 7
      ⟨17913, 18169, 1024, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od7_s1_66 :
    pcp011_odBoxOk 7
      ⟨18169, 18425, 1024, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od7_s1_67 :
    pcp011_odBoxOk 7
      ⟨18425, 18681, 1024, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od7_s1_68 :
    pcp011_odBoxOk 7
      ⟨18681, 18937, 1024, 30, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od7_s1_69 :
    pcp011_odBoxOk 7
      ⟨18937, 19193, 1024, 30, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od7_s1_70 :
    pcp011_odBoxOk 7
      ⟨19193, 19705, 1024, 30, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od7_s1_71 :
    pcp011_odBoxOk 7
      ⟨19705, 20217, 1024, 29, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od7_s1_72 :
    pcp011_odBoxOk 7
      ⟨20217, 20729, 1024, 29, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od7_s1_73 :
    pcp011_odBoxOk 7
      ⟨20729, 21241, 1024, 28, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od7_s1_74 :
    pcp011_odBoxOk 7
      ⟨21241, 21753, 1024, 28, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od7_s1_75 :
    pcp011_odBoxOk 7
      ⟨21753, 22265, 1024, 27, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od7_s1_76 :
    pcp011_odBoxOk 7
      ⟨22265, 22777, 1024, 27, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp011_od7_s1_77 :
    pcp011_odBoxOk 7
      ⟨22777, 23289, 1024, 26, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp011_od7_s1_78 :
    pcp011_odBoxOk 7
      ⟨23289, 23801, 1024, 26, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp011_od7_s1_79 :
    pcp011_odBoxOk 7
      ⟨23801, 24313, 1024, 25, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp011_od7_s1_80 :
    pcp011_odBoxOk 7
      ⟨24313, 24825, 1024, 25, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp011_od7_s1_81 :
    pcp011_odBoxOk 7
      ⟨24825, 25337, 1024, 24, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp011_od7_s1_82 :
    pcp011_odBoxOk 7
      ⟨25337, 25849, 1024, 24, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp011_od7_s1_83 :
    pcp011_odBoxOk 7
      ⟨25849, 26361, 1024, 23, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp011_od7_s1_84 :
    pcp011_odBoxOk 7
      ⟨26361, 26873, 1024, 23, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp011_od7_s1_85 :
    pcp011_odBoxOk 7
      ⟨26873, 27385, 1024, 22, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp011_od7_s1_86 :
    pcp011_odBoxOk 7
      ⟨27385, 27897, 1024, 22, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp011_od7_s1_87 :
    pcp011_odBoxOk 7
      ⟨27897, 28409, 1024, 21, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp011_od7_s1_88 :
    pcp011_odBoxOk 7
      ⟨28409, 28921, 1024, 21, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp011_od7_s1_89 :
    pcp011_odBoxOk 7
      ⟨28921, 29945, 1024, 20, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od7_s1_90 :
    pcp011_odBoxOk 7
      ⟨29945, 30969, 1024, 19, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp011_od7_s1_91 :
    pcp011_odBoxOk 7
      ⟨30969, 31993, 1024, 18, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp011_od7_s1_92 :
    pcp011_odBoxOk 7
      ⟨31993, 33017, 1024, 17, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp011_od7_s1_93 :
    pcp011_odBoxOk 7
      ⟨33017, 34041, 1024, 16, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp011_od7_s1_94 :
    pcp011_odBoxOk 7
      ⟨34041, 35065, 1024, 15, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp011_od7_s1_95 :
    pcp011_odBoxOk 7
      ⟨35065, 36089, 1024, 14, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp011_od7_s1_96 :
    pcp011_odBoxOk 7
      ⟨36089, 37113, 1024, 13, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp011_od7_s1_97 :
    pcp011_odBoxOk 7
      ⟨37113, 38137, 1024, 12, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp011_od7_s1_98 :
    pcp011_odBoxOk 7
      ⟨38137, 39161, 1024, 11, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp011_od7_s1_99 :
    pcp011_odBoxOk 7
      ⟨39161, 40185, 1024, 10, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp011_od7_s1_100 :
    pcp011_odBoxOk 7
      ⟨40185, 41209, 1024, 9, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp011_od7_s1_101 :
    pcp011_odBoxOk 7
      ⟨41209, 42233, 1024, 8, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp011_od7_s1_102 :
    pcp011_odBoxOk 7
      ⟨42233, 43257, 1024, 7, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp011_od7_s1_103 :
    pcp011_odBoxOk 7
      ⟨43257, 44281, 1024, 6, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp011_od7_s1_104 :
    pcp011_odBoxOk 7
      ⟨44281, 45305, 1024, 5, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp011_od7_s1_105 :
    pcp011_odBoxOk 7
      ⟨45305, 46329, 1024, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp011_od7_s1_106 :
    pcp011_odBoxOk 7
      ⟨46329, 47353, 1024, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp011_od7_s1_107 :
    pcp011_odBoxOk 7
      ⟨47353, 49152, 1024, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp011_od7_s1_boxes_c0 : List OddFastBox :=
  [⟨9110, 9111, 1024, 46, 19, 1, false⟩, ⟨9111, 9113, 1024, 46, 16, 1, false⟩,
   ⟨9113, 9117, 1024, 46, 15, 1, false⟩, ⟨9117, 9121, 1024, 46, 14, 1, false⟩,
   ⟨9121, 9129, 1024, 40, 14, 1, false⟩, ⟨9129, 9137, 1024, 40, 13, 1, false⟩,
   ⟨9137, 9145, 1024, 40, 12, 1, false⟩, ⟨9145, 9161, 1024, 40, 13, 1, false⟩,
   ⟨9161, 9177, 1024, 40, 12, 1, false⟩, ⟨9177, 9193, 1024, 40, 11, 1, false⟩,
   ⟨9193, 9209, 1024, 40, 11, 1, false⟩, ⟨9209, 9241, 1024, 40, 14, 1, false⟩,
   ⟨9241, 9273, 1024, 39, 11, 1, false⟩, ⟨9273, 9305, 1024, 39, 10, 1, false⟩,
   ⟨9305, 9337, 1024, 39, 10, 1, false⟩, ⟨9337, 9369, 1024, 39, 9, 1, false⟩,
   ⟨9369, 9401, 1024, 39, 9, 1, false⟩, ⟨9401, 9465, 1024, 39, 13, 1, false⟩,
   ⟨9465, 9529, 1024, 39, 10, 1, false⟩, ⟨9529, 9593, 1024, 39, 9, 1, false⟩,
   ⟨9593, 9657, 1024, 39, 9, 1, false⟩, ⟨9657, 9721, 1024, 39, 8, 1, false⟩,
   ⟨9721, 9785, 1024, 39, 8, 1, false⟩, ⟨9785, 9849, 1024, 39, 8, 1, false⟩,
   ⟨9849, 9913, 1024, 39, 7, 1, false⟩, ⟨9913, 9977, 1024, 39, 7, 1, false⟩,
   ⟨9977, 10105, 1024, 39, 11, 1, false⟩, ⟨10105, 10233, 1024, 39, 9, 1, false⟩,
   ⟨10233, 10361, 1024, 39, 8, 1, false⟩, ⟨10361, 10489, 1024, 38, 8, 1, false⟩,
   ⟨10489, 10617, 1024, 38, 7, 1, false⟩, ⟨10617, 10745, 1024, 38, 7, 1, false⟩,
   ⟨10745, 10873, 1024, 38, 7, 1, false⟩, ⟨10873, 11001, 1024, 38, 7, 1, false⟩,
   ⟨11001, 11129, 1024, 38, 7, 1, false⟩, ⟨11129, 11257, 1024, 38, 7, 1, false⟩,
   ⟨11257, 11385, 1024, 38, 6, 1, false⟩, ⟨11385, 11513, 1024, 37, 6, 1, false⟩,
   ⟨11513, 11641, 1024, 37, 6, 1, false⟩, ⟨11641, 11769, 1024, 37, 6, 1, false⟩,
   ⟨11769, 11897, 1024, 37, 6, 1, false⟩, ⟨11897, 12025, 1024, 37, 6, 1, false⟩,
   ⟨12025, 12281, 1024, 37, 9, 1, false⟩, ⟨12281, 12537, 1024, 37, 8, 1, false⟩,
   ⟨12537, 12793, 1024, 36, 7, 1, false⟩, ⟨12793, 13049, 1024, 36, 7, 1, false⟩,
   ⟨13049, 13305, 1024, 36, 7, 1, false⟩, ⟨13305, 13561, 1024, 36, 7, 1, false⟩,
   ⟨13561, 13817, 1024, 35, 7, 1, false⟩, ⟨13817, 14073, 1024, 35, 6, 1, false⟩,
   ⟨14073, 14329, 1024, 35, 6, 1, false⟩, ⟨14329, 14585, 1024, 35, 6, 1, false⟩,
   ⟨14585, 14841, 1024, 34, 6, 1, false⟩, ⟨14841, 15097, 1024, 34, 6, 1, false⟩,
   ⟨15097, 15353, 1024, 34, 6, 1, false⟩, ⟨15353, 15609, 1024, 34, 6, 1, false⟩,
   ⟨15609, 15865, 1024, 33, 6, 1, false⟩, ⟨15865, 16121, 1024, 33, 6, 1, false⟩,
   ⟨16121, 16377, 1024, 33, 5, 1, false⟩, ⟨16377, 16633, 1024, 33, 5, 1, false⟩]
def pcp011_od7_s1_boxes_c1 : List OddFastBox :=
  [⟨16633, 16889, 1024, 32, 5, 1, false⟩, ⟨16889, 17145, 1024, 32, 5, 1, false⟩,
   ⟨17145, 17401, 1024, 32, 5, 1, false⟩, ⟨17401, 17657, 1024, 32, 5, 1, false⟩,
   ⟨17657, 17913, 1024, 31, 5, 1, false⟩, ⟨17913, 18169, 1024, 31, 5, 1, false⟩,
   ⟨18169, 18425, 1024, 31, 5, 1, false⟩, ⟨18425, 18681, 1024, 31, 5, 1, false⟩,
   ⟨18681, 18937, 1024, 30, 5, 1, false⟩, ⟨18937, 19193, 1024, 30, 5, 1, false⟩,
   ⟨19193, 19705, 1024, 30, 8, 1, false⟩, ⟨19705, 20217, 1024, 29, 7, 1, false⟩,
   ⟨20217, 20729, 1024, 29, 6, 1, false⟩, ⟨20729, 21241, 1024, 28, 6, 1, false⟩,
   ⟨21241, 21753, 1024, 28, 6, 1, false⟩, ⟨21753, 22265, 1024, 27, 6, 1, false⟩,
   ⟨22265, 22777, 1024, 27, 7, 0, false⟩, ⟨22777, 23289, 1024, 26, 6, 0, false⟩,
   ⟨23289, 23801, 1024, 26, 6, 0, false⟩, ⟨23801, 24313, 1024, 25, 5, 0, false⟩,
   ⟨24313, 24825, 1024, 25, 5, 0, false⟩, ⟨24825, 25337, 1024, 24, 5, 0, false⟩,
   ⟨25337, 25849, 1024, 24, 5, 0, false⟩, ⟨25849, 26361, 1024, 23, 5, 0, false⟩,
   ⟨26361, 26873, 1024, 23, 5, 0, false⟩, ⟨26873, 27385, 1024, 22, 5, 0, false⟩,
   ⟨27385, 27897, 1024, 22, 5, 0, false⟩, ⟨27897, 28409, 1024, 21, 5, 0, false⟩,
   ⟨28409, 28921, 1024, 21, 5, 0, false⟩, ⟨28921, 29945, 1024, 20, 7, 1, false⟩,
   ⟨29945, 30969, 1024, 19, 7, 0, false⟩, ⟨30969, 31993, 1024, 18, 6, 0, false⟩,
   ⟨31993, 33017, 1024, 17, 6, 0, false⟩, ⟨33017, 34041, 1024, 16, 6, 0, false⟩,
   ⟨34041, 35065, 1024, 15, 5, 0, false⟩, ⟨35065, 36089, 1024, 14, 5, 0, false⟩,
   ⟨36089, 37113, 1024, 13, 5, 0, false⟩, ⟨37113, 38137, 1024, 12, 5, 0, false⟩,
   ⟨38137, 39161, 1024, 11, 5, 0, false⟩, ⟨39161, 40185, 1024, 10, 5, 0, false⟩,
   ⟨40185, 41209, 1024, 9, 5, 0, false⟩, ⟨41209, 42233, 1024, 8, 5, 0, false⟩,
   ⟨42233, 43257, 1024, 7, 5, 0, false⟩, ⟨43257, 44281, 1024, 6, 4, 0, false⟩,
   ⟨44281, 45305, 1024, 5, 4, 0, false⟩, ⟨45305, 46329, 1024, 4, 4, 0, false⟩,
   ⟨46329, 47353, 1024, 3, 3, 0, false⟩, ⟨47353, 49152, 1024, 2, 2, 0, false⟩]
def pcp011_od7_s1_boxes : List OddFastBox :=
  pcp011_od7_s1_boxes_c0 ++ pcp011_od7_s1_boxes_c1
private theorem pcp011_od7_s1_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp011_pPos pcp011_pNeg pcp011_pPosCol pcp011_pNegCol
      5170 5184 13965 13975 10000 7 48 1 49152 1024
      16633 1024 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp011_pPos pcp011_pNeg pcp011_pPosCol pcp011_pNegCol
      5170 5184 13965 13975 10000 7 48 1 49152 1024
      9110 1024 (pcp011_od7_s1_boxes_c0 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp011_od7_s1_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od7_s1_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od7_s1_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od7_s1_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od7_s1_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od7_s1_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od7_s1_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od7_s1_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od7_s1_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od7_s1_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od7_s1_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od7_s1_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od7_s1_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od7_s1_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od7_s1_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od7_s1_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od7_s1_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od7_s1_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od7_s1_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od7_s1_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od7_s1_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od7_s1_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od7_s1_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od7_s1_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od7_s1_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od7_s1_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od7_s1_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od7_s1_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od7_s1_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od7_s1_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od7_s1_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od7_s1_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od7_s1_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od7_s1_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od7_s1_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od7_s1_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od7_s1_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od7_s1_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od7_s1_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od7_s1_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od7_s1_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od7_s1_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od7_s1_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od7_s1_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od7_s1_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od7_s1_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od7_s1_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od7_s1_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od7_s1_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od7_s1_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od7_s1_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od7_s1_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od7_s1_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od7_s1_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od7_s1_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od7_s1_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od7_s1_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od7_s1_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od7_s1_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od7_s1_59 <|
  hr
private theorem pcp011_od7_s1_ok_last :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp011_pPos pcp011_pNeg pcp011_pPosCol pcp011_pNegCol
      5170 5184 13965 13975 10000 7 48 1 49152 1024
      16633 1024 pcp011_od7_s1_boxes_c1 = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp011_od7_s1_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od7_s1_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od7_s1_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od7_s1_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od7_s1_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od7_s1_65 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od7_s1_66 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od7_s1_67 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od7_s1_68 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od7_s1_69 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od7_s1_70 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od7_s1_71 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od7_s1_72 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od7_s1_73 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od7_s1_74 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od7_s1_75 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od7_s1_76 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od7_s1_77 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od7_s1_78 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od7_s1_79 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od7_s1_80 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od7_s1_81 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od7_s1_82 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od7_s1_83 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od7_s1_84 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od7_s1_85 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od7_s1_86 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od7_s1_87 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od7_s1_88 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od7_s1_89 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od7_s1_90 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od7_s1_91 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od7_s1_92 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od7_s1_93 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od7_s1_94 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od7_s1_95 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od7_s1_96 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od7_s1_97 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od7_s1_98 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od7_s1_99 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od7_s1_100 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od7_s1_101 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od7_s1_102 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od7_s1_103 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od7_s1_104 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od7_s1_105 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od7_s1_106 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od7_s1_107 <|
  checkOddSegFast_nil (by decide)
theorem pcp011_od7_s1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp011_pPos pcp011_pNeg pcp011_pPosCol pcp011_pNegCol
      5170 5184 13965 13975 10000 7 48 1 49152 1024
      9110 1024 pcp011_od7_s1_boxes = true :=
  pcp011_od7_s1_ok_s0 <|
  pcp011_od7_s1_ok_last

theorem pcp011_od7_s1 :
    OnRect 5170 5184 13965 13975 10000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp011_alpha 48 1 7
        9110 1024 49152 1024) :=
  pcp011_oddSeg 7 9110 1024 (by decide) 49152 1024 (by decide)
    pcp011_od7_s1_boxes rfl pcp011_od7_s1_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
