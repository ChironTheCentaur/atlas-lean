/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP011Core

/-!
# Parent Odd Continuum Chunk 8 for `[517/1000,324/625]x[2793/2000,559/400]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp011_od8_s0_0 :
    pcp011_odBoxOk 8
      ⟨72, 73, 8, 39, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp011_od8_s0_1 :
    pcp011_odBoxOk 8
      ⟨73, 74, 8, 39, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp011_od8_s0_2 :
    pcp011_odBoxOk 8
      ⟨74, 75, 8, 39, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp011_od8_s0_3 :
    pcp011_odBoxOk 8
      ⟨150, 151, 16, 39, 8, 1, true⟩ = true := by
  decide +kernel
theorem pcp011_od8_s0_4 :
    pcp011_odBoxOk 8
      ⟨151, 152, 16, 39, 8, 1, true⟩ = true := by
  decide +kernel
theorem pcp011_od8_s0_5 :
    pcp011_odBoxOk 8
      ⟨152, 153, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od8_s0_6 :
    pcp011_odBoxOk 8
      ⟨153, 154, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od8_s0_7 :
    pcp011_odBoxOk 8
      ⟨154, 155, 16, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od8_s0_8 :
    pcp011_odBoxOk 8
      ⟨155, 156, 16, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od8_s0_9 :
    pcp011_odBoxOk 8
      ⟨156, 157, 16, 39, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od8_s0_10 :
    pcp011_odBoxOk 8
      ⟨157, 158, 16, 39, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od8_s0_11 :
    pcp011_odBoxOk 8
      ⟨316, 317, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od8_s0_12 :
    pcp011_odBoxOk 8
      ⟨317, 318, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od8_s0_13 :
    pcp011_odBoxOk 8
      ⟨318, 319, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od8_s0_14 :
    pcp011_odBoxOk 8
      ⟨319, 320, 32, 39, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od8_s0_15 :
    pcp011_odBoxOk 8
      ⟨320, 321, 32, 38, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od8_s0_16 :
    pcp011_odBoxOk 8
      ⟨642, 643, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od8_s0_17 :
    pcp011_odBoxOk 8
      ⟨643, 644, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od8_s0_18 :
    pcp011_odBoxOk 8
      ⟨644, 645, 64, 38, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od8_s0_19 :
    pcp011_odBoxOk 8
      ⟨645, 646, 64, 38, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od8_s0_20 :
    pcp011_odBoxOk 8
      ⟨646, 647, 64, 38, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od8_s0_21 :
    pcp011_odBoxOk 8
      ⟨1294, 1295, 128, 38, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od8_s0_22 :
    pcp011_odBoxOk 8
      ⟨1295, 1296, 128, 38, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od8_s0_23 :
    pcp011_odBoxOk 8
      ⟨1296, 1297, 128, 38, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od8_s0_24 :
    pcp011_odBoxOk 8
      ⟨2594, 2595, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od8_s0_25 :
    pcp011_odBoxOk 8
      ⟨2595, 2596, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od8_s0_26 :
    pcp011_odBoxOk 8
      ⟨5192, 5193, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od8_s0_27 :
    pcp011_odBoxOk 8
      ⟨10386, 10387, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
def pcp011_od8_s0_boxes : List OddFastBox :=
  [⟨72, 73, 8, 39, 10, 1, true⟩, ⟨73, 74, 8, 39, 9, 1, true⟩, ⟨74, 75, 8, 39, 9, 1, true⟩,
   ⟨150, 151, 16, 39, 8, 1, true⟩, ⟨151, 152, 16, 39, 8, 1, true⟩,
   ⟨152, 153, 16, 39, 8, 1, false⟩, ⟨153, 154, 16, 39, 8, 1, false⟩,
   ⟨154, 155, 16, 39, 9, 1, false⟩, ⟨155, 156, 16, 39, 9, 1, false⟩,
   ⟨156, 157, 16, 39, 10, 1, false⟩, ⟨157, 158, 16, 39, 11, 1, false⟩,
   ⟨316, 317, 32, 39, 9, 1, false⟩, ⟨317, 318, 32, 39, 9, 1, false⟩,
   ⟨318, 319, 32, 39, 9, 1, false⟩, ⟨319, 320, 32, 39, 10, 1, false⟩,
   ⟨320, 321, 32, 38, 11, 1, false⟩, ⟨642, 643, 64, 38, 10, 1, false⟩,
   ⟨643, 644, 64, 38, 10, 1, false⟩, ⟨644, 645, 64, 38, 11, 1, false⟩,
   ⟨645, 646, 64, 38, 11, 1, false⟩, ⟨646, 647, 64, 38, 13, 1, false⟩,
   ⟨1294, 1295, 128, 38, 11, 1, false⟩, ⟨1295, 1296, 128, 38, 12, 1, false⟩,
   ⟨1296, 1297, 128, 38, 13, 1, false⟩, ⟨2594, 2595, 256, 44, 13, 1, false⟩,
   ⟨2595, 2596, 256, 44, 14, 1, false⟩, ⟨5192, 5193, 512, 44, 14, 1, false⟩,
   ⟨10386, 10387, 1024, 44, 15, 1, false⟩]
theorem pcp011_od8_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp011_pPos pcp011_pNeg pcp011_pPosCol pcp011_pNegCol
      5170 5184 13965 13975 10000 8 48 1 10387 1024 72 8 pcp011_od8_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp011_od8_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od8_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od8_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od8_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od8_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od8_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od8_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od8_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od8_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od8_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od8_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od8_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od8_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od8_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od8_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od8_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od8_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od8_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od8_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od8_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od8_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od8_s0_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od8_s0_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od8_s0_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od8_s0_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od8_s0_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od8_s0_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od8_s0_27 <|
  checkOddSegFast_nil (by decide)

theorem pcp011_od8_s0 :
    OnRect 5170 5184 13965 13975 10000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp011_alpha 48 1 8
        72 8 10387 1024) :=
  pcp011_oddSeg 8 72 8 (by decide) 10387 1024 (by decide)
    pcp011_od8_s0_boxes rfl pcp011_od8_s0_ok

theorem pcp011_od8_s1_0 :
    pcp011_odBoxOk 8
      ⟨10419, 10421, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od8_s1_1 :
    pcp011_odBoxOk 8
      ⟨10421, 10425, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od8_s1_2 :
    pcp011_odBoxOk 8
      ⟨10425, 10433, 1024, 38, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od8_s1_3 :
    pcp011_odBoxOk 8
      ⟨10433, 10449, 1024, 38, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od8_s1_4 :
    pcp011_odBoxOk 8
      ⟨10449, 10465, 1024, 38, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od8_s1_5 :
    pcp011_odBoxOk 8
      ⟨10465, 10481, 1024, 38, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od8_s1_6 :
    pcp011_odBoxOk 8
      ⟨10481, 10497, 1024, 38, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od8_s1_7 :
    pcp011_odBoxOk 8
      ⟨10497, 10513, 1024, 38, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od8_s1_8 :
    pcp011_odBoxOk 8
      ⟨10513, 10545, 1024, 38, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od8_s1_9 :
    pcp011_odBoxOk 8
      ⟨10545, 10577, 1024, 38, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od8_s1_10 :
    pcp011_odBoxOk 8
      ⟨10577, 10609, 1024, 38, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od8_s1_11 :
    pcp011_odBoxOk 8
      ⟨10609, 10641, 1024, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od8_s1_12 :
    pcp011_odBoxOk 8
      ⟨10641, 10673, 1024, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od8_s1_13 :
    pcp011_odBoxOk 8
      ⟨10673, 10705, 1024, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od8_s1_14 :
    pcp011_odBoxOk 8
      ⟨10705, 10737, 1024, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od8_s1_15 :
    pcp011_odBoxOk 8
      ⟨10737, 10801, 1024, 38, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od8_s1_16 :
    pcp011_odBoxOk 8
      ⟨10801, 10865, 1024, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od8_s1_17 :
    pcp011_odBoxOk 8
      ⟨10865, 10929, 1024, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od8_s1_18 :
    pcp011_odBoxOk 8
      ⟨10929, 10993, 1024, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od8_s1_19 :
    pcp011_odBoxOk 8
      ⟨10993, 11057, 1024, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od8_s1_20 :
    pcp011_odBoxOk 8
      ⟨11057, 11121, 1024, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od8_s1_21 :
    pcp011_odBoxOk 8
      ⟨11121, 11185, 1024, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od8_s1_22 :
    pcp011_odBoxOk 8
      ⟨11185, 11249, 1024, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od8_s1_23 :
    pcp011_odBoxOk 8
      ⟨11249, 11313, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od8_s1_24 :
    pcp011_odBoxOk 8
      ⟨11313, 11377, 1024, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od8_s1_25 :
    pcp011_odBoxOk 8
      ⟨11377, 11441, 1024, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od8_s1_26 :
    pcp011_odBoxOk 8
      ⟨11441, 11505, 1024, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od8_s1_27 :
    pcp011_odBoxOk 8
      ⟨11505, 11569, 1024, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od8_s1_28 :
    pcp011_odBoxOk 8
      ⟨11569, 11633, 1024, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od8_s1_29 :
    pcp011_odBoxOk 8
      ⟨11633, 11761, 1024, 37, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od8_s1_30 :
    pcp011_odBoxOk 8
      ⟨11761, 11889, 1024, 37, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od8_s1_31 :
    pcp011_odBoxOk 8
      ⟨11889, 12017, 1024, 37, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od8_s1_32 :
    pcp011_odBoxOk 8
      ⟨12017, 12145, 1024, 37, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od8_s1_33 :
    pcp011_odBoxOk 8
      ⟨12145, 12273, 1024, 37, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od8_s1_34 :
    pcp011_odBoxOk 8
      ⟨12273, 12401, 1024, 37, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od8_s1_35 :
    pcp011_odBoxOk 8
      ⟨12401, 12529, 1024, 36, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od8_s1_36 :
    pcp011_odBoxOk 8
      ⟨12529, 12657, 1024, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od8_s1_37 :
    pcp011_odBoxOk 8
      ⟨12657, 12785, 1024, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od8_s1_38 :
    pcp011_odBoxOk 8
      ⟨12785, 12913, 1024, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od8_s1_39 :
    pcp011_odBoxOk 8
      ⟨12913, 13041, 1024, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od8_s1_40 :
    pcp011_odBoxOk 8
      ⟨13041, 13169, 1024, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od8_s1_41 :
    pcp011_odBoxOk 8
      ⟨13169, 13297, 1024, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od8_s1_42 :
    pcp011_odBoxOk 8
      ⟨13297, 13425, 1024, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od8_s1_43 :
    pcp011_odBoxOk 8
      ⟨13425, 13553, 1024, 35, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od8_s1_44 :
    pcp011_odBoxOk 8
      ⟨13553, 13681, 1024, 35, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od8_s1_45 :
    pcp011_odBoxOk 8
      ⟨13681, 13809, 1024, 35, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od8_s1_46 :
    pcp011_odBoxOk 8
      ⟨13809, 13937, 1024, 35, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od8_s1_47 :
    pcp011_odBoxOk 8
      ⟨13937, 14065, 1024, 35, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od8_s1_48 :
    pcp011_odBoxOk 8
      ⟨14065, 14193, 1024, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od8_s1_49 :
    pcp011_odBoxOk 8
      ⟨14193, 14321, 1024, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od8_s1_50 :
    pcp011_odBoxOk 8
      ⟨14321, 14449, 1024, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od8_s1_51 :
    pcp011_odBoxOk 8
      ⟨14449, 14577, 1024, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od8_s1_52 :
    pcp011_odBoxOk 8
      ⟨14577, 14705, 1024, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od8_s1_53 :
    pcp011_odBoxOk 8
      ⟨14705, 14833, 1024, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od8_s1_54 :
    pcp011_odBoxOk 8
      ⟨14833, 14961, 1024, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od8_s1_55 :
    pcp011_odBoxOk 8
      ⟨14961, 15217, 1024, 34, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od8_s1_56 :
    pcp011_odBoxOk 8
      ⟨15217, 15473, 1024, 34, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od8_s1_57 :
    pcp011_odBoxOk 8
      ⟨15473, 15729, 1024, 33, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od8_s1_58 :
    pcp011_odBoxOk 8
      ⟨15729, 15985, 1024, 33, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od8_s1_59 :
    pcp011_odBoxOk 8
      ⟨15985, 16241, 1024, 33, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od8_s1_60 :
    pcp011_odBoxOk 8
      ⟨16241, 16497, 1024, 33, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od8_s1_61 :
    pcp011_odBoxOk 8
      ⟨16497, 16753, 1024, 32, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od8_s1_62 :
    pcp011_odBoxOk 8
      ⟨16753, 17009, 1024, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od8_s1_63 :
    pcp011_odBoxOk 8
      ⟨17009, 17265, 1024, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od8_s1_64 :
    pcp011_odBoxOk 8
      ⟨17265, 17521, 1024, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od8_s1_65 :
    pcp011_odBoxOk 8
      ⟨17521, 17777, 1024, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od8_s1_66 :
    pcp011_odBoxOk 8
      ⟨17777, 18033, 1024, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od8_s1_67 :
    pcp011_odBoxOk 8
      ⟨18033, 18289, 1024, 31, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp011_od8_s1_68 :
    pcp011_odBoxOk 8
      ⟨18289, 18545, 1024, 31, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp011_od8_s1_69 :
    pcp011_odBoxOk 8
      ⟨18545, 19057, 1024, 30, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od8_s1_70 :
    pcp011_odBoxOk 8
      ⟨19057, 19569, 1024, 30, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od8_s1_71 :
    pcp011_odBoxOk 8
      ⟨19569, 20081, 1024, 29, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od8_s1_72 :
    pcp011_odBoxOk 8
      ⟨20081, 20593, 1024, 29, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp011_od8_s1_73 :
    pcp011_odBoxOk 8
      ⟨20593, 21105, 1024, 28, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp011_od8_s1_74 :
    pcp011_odBoxOk 8
      ⟨21105, 21617, 1024, 28, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp011_od8_s1_75 :
    pcp011_odBoxOk 8
      ⟨21617, 22129, 1024, 27, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp011_od8_s1_76 :
    pcp011_odBoxOk 8
      ⟨22129, 22641, 1024, 27, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp011_od8_s1_77 :
    pcp011_odBoxOk 8
      ⟨22641, 23153, 1024, 26, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp011_od8_s1_78 :
    pcp011_odBoxOk 8
      ⟨23153, 23665, 1024, 26, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp011_od8_s1_79 :
    pcp011_odBoxOk 8
      ⟨23665, 24177, 1024, 25, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp011_od8_s1_80 :
    pcp011_odBoxOk 8
      ⟨24177, 24689, 1024, 25, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp011_od8_s1_81 :
    pcp011_odBoxOk 8
      ⟨24689, 25201, 1024, 24, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp011_od8_s1_82 :
    pcp011_odBoxOk 8
      ⟨25201, 26225, 1024, 24, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od8_s1_83 :
    pcp011_odBoxOk 8
      ⟨26225, 27249, 1024, 23, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp011_od8_s1_84 :
    pcp011_odBoxOk 8
      ⟨27249, 28273, 1024, 22, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp011_od8_s1_85 :
    pcp011_odBoxOk 8
      ⟨28273, 29297, 1024, 21, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp011_od8_s1_86 :
    pcp011_odBoxOk 8
      ⟨29297, 30321, 1024, 20, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp011_od8_s1_87 :
    pcp011_odBoxOk 8
      ⟨30321, 31345, 1024, 19, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp011_od8_s1_88 :
    pcp011_odBoxOk 8
      ⟨31345, 32369, 1024, 18, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp011_od8_s1_89 :
    pcp011_odBoxOk 8
      ⟨32369, 33393, 1024, 17, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp011_od8_s1_90 :
    pcp011_odBoxOk 8
      ⟨33393, 34417, 1024, 16, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp011_od8_s1_91 :
    pcp011_odBoxOk 8
      ⟨34417, 35441, 1024, 15, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp011_od8_s1_92 :
    pcp011_odBoxOk 8
      ⟨35441, 36465, 1024, 14, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp011_od8_s1_93 :
    pcp011_odBoxOk 8
      ⟨36465, 37489, 1024, 13, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp011_od8_s1_94 :
    pcp011_odBoxOk 8
      ⟨37489, 38513, 1024, 12, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp011_od8_s1_95 :
    pcp011_odBoxOk 8
      ⟨38513, 39537, 1024, 11, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp011_od8_s1_96 :
    pcp011_odBoxOk 8
      ⟨39537, 40561, 1024, 10, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp011_od8_s1_97 :
    pcp011_odBoxOk 8
      ⟨40561, 42609, 1024, 9, 8, 0, false⟩ = true := by
  decide +kernel
theorem pcp011_od8_s1_98 :
    pcp011_odBoxOk 8
      ⟨42609, 44657, 1024, 7, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp011_od8_s1_99 :
    pcp011_odBoxOk 8
      ⟨44657, 46705, 1024, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp011_od8_s1_100 :
    pcp011_odBoxOk 8
      ⟨46705, 49152, 1024, 3, 3, 0, false⟩ = true := by
  decide +kernel
def pcp011_od8_s1_boxes_c0 : List OddFastBox :=
  [⟨10419, 10421, 1024, 44, 12, 1, false⟩, ⟨10421, 10425, 1024, 44, 12, 1, false⟩,
   ⟨10425, 10433, 1024, 38, 12, 1, false⟩, ⟨10433, 10449, 1024, 38, 15, 1, false⟩,
   ⟨10449, 10465, 1024, 38, 11, 1, false⟩, ⟨10465, 10481, 1024, 38, 11, 1, false⟩,
   ⟨10481, 10497, 1024, 38, 10, 1, false⟩, ⟨10497, 10513, 1024, 38, 10, 1, false⟩,
   ⟨10513, 10545, 1024, 38, 11, 1, false⟩, ⟨10545, 10577, 1024, 38, 10, 1, false⟩,
   ⟨10577, 10609, 1024, 38, 10, 1, false⟩, ⟨10609, 10641, 1024, 38, 9, 1, false⟩,
   ⟨10641, 10673, 1024, 38, 9, 1, false⟩, ⟨10673, 10705, 1024, 38, 9, 1, false⟩,
   ⟨10705, 10737, 1024, 38, 9, 1, false⟩, ⟨10737, 10801, 1024, 38, 11, 1, false⟩,
   ⟨10801, 10865, 1024, 38, 9, 1, false⟩, ⟨10865, 10929, 1024, 38, 9, 1, false⟩,
   ⟨10929, 10993, 1024, 38, 9, 1, false⟩, ⟨10993, 11057, 1024, 38, 8, 1, false⟩,
   ⟨11057, 11121, 1024, 38, 8, 1, false⟩, ⟨11121, 11185, 1024, 38, 8, 1, false⟩,
   ⟨11185, 11249, 1024, 38, 8, 1, false⟩, ⟨11249, 11313, 1024, 38, 7, 1, false⟩,
   ⟨11313, 11377, 1024, 37, 7, 1, false⟩, ⟨11377, 11441, 1024, 37, 7, 1, false⟩,
   ⟨11441, 11505, 1024, 37, 7, 1, false⟩, ⟨11505, 11569, 1024, 37, 7, 1, false⟩,
   ⟨11569, 11633, 1024, 37, 7, 1, false⟩, ⟨11633, 11761, 1024, 37, 11, 1, false⟩,
   ⟨11761, 11889, 1024, 37, 9, 1, false⟩, ⟨11889, 12017, 1024, 37, 9, 1, false⟩,
   ⟨12017, 12145, 1024, 37, 8, 1, false⟩, ⟨12145, 12273, 1024, 37, 8, 1, false⟩,
   ⟨12273, 12401, 1024, 37, 8, 1, false⟩, ⟨12401, 12529, 1024, 36, 8, 1, false⟩,
   ⟨12529, 12657, 1024, 36, 7, 1, false⟩, ⟨12657, 12785, 1024, 36, 7, 1, false⟩,
   ⟨12785, 12913, 1024, 36, 7, 1, false⟩, ⟨12913, 13041, 1024, 36, 7, 1, false⟩,
   ⟨13041, 13169, 1024, 36, 7, 1, false⟩, ⟨13169, 13297, 1024, 36, 7, 1, false⟩,
   ⟨13297, 13425, 1024, 36, 7, 1, false⟩, ⟨13425, 13553, 1024, 35, 7, 1, false⟩,
   ⟨13553, 13681, 1024, 35, 7, 1, false⟩, ⟨13681, 13809, 1024, 35, 7, 1, false⟩,
   ⟨13809, 13937, 1024, 35, 7, 1, false⟩, ⟨13937, 14065, 1024, 35, 7, 1, false⟩,
   ⟨14065, 14193, 1024, 35, 6, 1, false⟩, ⟨14193, 14321, 1024, 35, 6, 1, false⟩,
   ⟨14321, 14449, 1024, 35, 6, 1, false⟩, ⟨14449, 14577, 1024, 34, 6, 1, false⟩,
   ⟨14577, 14705, 1024, 34, 6, 1, false⟩, ⟨14705, 14833, 1024, 34, 6, 1, false⟩,
   ⟨14833, 14961, 1024, 34, 6, 1, false⟩, ⟨14961, 15217, 1024, 34, 9, 1, false⟩,
   ⟨15217, 15473, 1024, 34, 7, 1, false⟩, ⟨15473, 15729, 1024, 33, 7, 1, false⟩,
   ⟨15729, 15985, 1024, 33, 7, 1, false⟩, ⟨15985, 16241, 1024, 33, 6, 1, false⟩]
def pcp011_od8_s1_boxes_c1 : List OddFastBox :=
  [⟨16241, 16497, 1024, 33, 6, 1, false⟩, ⟨16497, 16753, 1024, 32, 6, 1, false⟩,
   ⟨16753, 17009, 1024, 32, 5, 1, false⟩, ⟨17009, 17265, 1024, 32, 5, 1, false⟩,
   ⟨17265, 17521, 1024, 32, 5, 1, false⟩, ⟨17521, 17777, 1024, 31, 5, 1, false⟩,
   ⟨17777, 18033, 1024, 31, 5, 1, false⟩, ⟨18033, 18289, 1024, 31, 7, 0, false⟩,
   ⟨18289, 18545, 1024, 31, 6, 0, false⟩, ⟨18545, 19057, 1024, 30, 7, 1, false⟩,
   ⟨19057, 19569, 1024, 30, 6, 1, false⟩, ⟨19569, 20081, 1024, 29, 6, 1, false⟩,
   ⟨20081, 20593, 1024, 29, 6, 0, false⟩, ⟨20593, 21105, 1024, 28, 6, 0, false⟩,
   ⟨21105, 21617, 1024, 28, 5, 0, false⟩, ⟨21617, 22129, 1024, 27, 5, 0, false⟩,
   ⟨22129, 22641, 1024, 27, 5, 0, false⟩, ⟨22641, 23153, 1024, 26, 5, 0, false⟩,
   ⟨23153, 23665, 1024, 26, 5, 0, false⟩, ⟨23665, 24177, 1024, 25, 5, 0, false⟩,
   ⟨24177, 24689, 1024, 25, 5, 0, false⟩, ⟨24689, 25201, 1024, 24, 5, 0, false⟩,
   ⟨25201, 26225, 1024, 24, 8, 1, false⟩, ⟨26225, 27249, 1024, 23, 7, 0, false⟩,
   ⟨27249, 28273, 1024, 22, 6, 0, false⟩, ⟨28273, 29297, 1024, 21, 5, 0, false⟩,
   ⟨29297, 30321, 1024, 20, 5, 0, false⟩, ⟨30321, 31345, 1024, 19, 5, 0, false⟩,
   ⟨31345, 32369, 1024, 18, 5, 0, false⟩, ⟨32369, 33393, 1024, 17, 5, 0, false⟩,
   ⟨33393, 34417, 1024, 16, 5, 0, false⟩, ⟨34417, 35441, 1024, 15, 5, 0, false⟩,
   ⟨35441, 36465, 1024, 14, 5, 0, false⟩, ⟨36465, 37489, 1024, 13, 4, 0, false⟩,
   ⟨37489, 38513, 1024, 12, 4, 0, false⟩, ⟨38513, 39537, 1024, 11, 4, 0, false⟩,
   ⟨39537, 40561, 1024, 10, 4, 0, false⟩, ⟨40561, 42609, 1024, 9, 8, 0, false⟩,
   ⟨42609, 44657, 1024, 7, 6, 0, false⟩, ⟨44657, 46705, 1024, 5, 5, 0, false⟩,
   ⟨46705, 49152, 1024, 3, 3, 0, false⟩]
def pcp011_od8_s1_boxes : List OddFastBox :=
  pcp011_od8_s1_boxes_c0 ++ pcp011_od8_s1_boxes_c1
private theorem pcp011_od8_s1_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp011_pPos pcp011_pNeg pcp011_pPosCol pcp011_pNegCol
      5170 5184 13965 13975 10000 8 48 1 49152 1024
      16241 1024 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp011_pPos pcp011_pNeg pcp011_pPosCol pcp011_pNegCol
      5170 5184 13965 13975 10000 8 48 1 49152 1024
      10419 1024 (pcp011_od8_s1_boxes_c0 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp011_od8_s1_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od8_s1_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od8_s1_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od8_s1_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od8_s1_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od8_s1_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od8_s1_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od8_s1_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od8_s1_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od8_s1_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od8_s1_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od8_s1_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od8_s1_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od8_s1_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od8_s1_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od8_s1_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od8_s1_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od8_s1_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od8_s1_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od8_s1_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od8_s1_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od8_s1_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od8_s1_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od8_s1_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od8_s1_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od8_s1_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od8_s1_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od8_s1_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od8_s1_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od8_s1_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od8_s1_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od8_s1_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od8_s1_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od8_s1_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od8_s1_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od8_s1_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od8_s1_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od8_s1_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od8_s1_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od8_s1_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od8_s1_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od8_s1_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od8_s1_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od8_s1_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od8_s1_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od8_s1_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od8_s1_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od8_s1_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od8_s1_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od8_s1_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od8_s1_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od8_s1_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od8_s1_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od8_s1_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od8_s1_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od8_s1_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od8_s1_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od8_s1_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od8_s1_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od8_s1_59 <|
  hr
private theorem pcp011_od8_s1_ok_last :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp011_pPos pcp011_pNeg pcp011_pPosCol pcp011_pNegCol
      5170 5184 13965 13975 10000 8 48 1 49152 1024
      16241 1024 pcp011_od8_s1_boxes_c1 = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp011_od8_s1_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od8_s1_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od8_s1_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od8_s1_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od8_s1_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od8_s1_65 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od8_s1_66 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od8_s1_67 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od8_s1_68 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od8_s1_69 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od8_s1_70 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od8_s1_71 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od8_s1_72 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od8_s1_73 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od8_s1_74 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od8_s1_75 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od8_s1_76 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od8_s1_77 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od8_s1_78 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od8_s1_79 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od8_s1_80 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od8_s1_81 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od8_s1_82 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od8_s1_83 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od8_s1_84 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od8_s1_85 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od8_s1_86 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od8_s1_87 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od8_s1_88 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od8_s1_89 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od8_s1_90 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od8_s1_91 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od8_s1_92 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od8_s1_93 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od8_s1_94 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od8_s1_95 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od8_s1_96 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od8_s1_97 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od8_s1_98 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od8_s1_99 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od8_s1_100 <|
  checkOddSegFast_nil (by decide)
theorem pcp011_od8_s1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp011_pPos pcp011_pNeg pcp011_pPosCol pcp011_pNegCol
      5170 5184 13965 13975 10000 8 48 1 49152 1024
      10419 1024 pcp011_od8_s1_boxes = true :=
  pcp011_od8_s1_ok_s0 <|
  pcp011_od8_s1_ok_last

theorem pcp011_od8_s1 :
    OnRect 5170 5184 13965 13975 10000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp011_alpha 48 1 8
        10419 1024 49152 1024) :=
  pcp011_oddSeg 8 10419 1024 (by decide) 49152 1024 (by decide)
    pcp011_od8_s1_boxes rfl pcp011_od8_s1_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
