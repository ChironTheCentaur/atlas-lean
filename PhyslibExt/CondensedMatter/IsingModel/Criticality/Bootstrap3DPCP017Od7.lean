/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP017Core

/-!
# Parent Odd Continuum Chunk 7 for `[517/1000,324/625]x[2767/2000,5549/4000]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp017_od7_s0_0 :
    pcp017_odBoxOk 7
      ⟨128, 129, 16, 40, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp017_od7_s0_1 :
    pcp017_odBoxOk 7
      ⟨129, 130, 16, 40, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp017_od7_s0_2 :
    pcp017_odBoxOk 7
      ⟨130, 131, 16, 40, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp017_od7_s0_3 :
    pcp017_odBoxOk 7
      ⟨131, 132, 16, 40, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp017_od7_s0_4 :
    pcp017_odBoxOk 7
      ⟨132, 133, 16, 40, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp017_od7_s0_5 :
    pcp017_odBoxOk 7
      ⟨133, 134, 16, 40, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp017_od7_s0_6 :
    pcp017_odBoxOk 7
      ⟨134, 135, 16, 40, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp017_od7_s0_7 :
    pcp017_odBoxOk 7
      ⟨135, 136, 16, 40, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp017_od7_s0_8 :
    pcp017_odBoxOk 7
      ⟨272, 273, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od7_s0_9 :
    pcp017_odBoxOk 7
      ⟨273, 274, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od7_s0_10 :
    pcp017_odBoxOk 7
      ⟨274, 275, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od7_s0_11 :
    pcp017_odBoxOk 7
      ⟨275, 276, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od7_s0_12 :
    pcp017_odBoxOk 7
      ⟨276, 277, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od7_s0_13 :
    pcp017_odBoxOk 7
      ⟨277, 278, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od7_s0_14 :
    pcp017_odBoxOk 7
      ⟨278, 279, 32, 40, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od7_s0_15 :
    pcp017_odBoxOk 7
      ⟨279, 280, 32, 40, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od7_s0_16 :
    pcp017_odBoxOk 7
      ⟨560, 561, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od7_s0_17 :
    pcp017_odBoxOk 7
      ⟨561, 562, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od7_s0_18 :
    pcp017_odBoxOk 7
      ⟨562, 563, 64, 40, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od7_s0_19 :
    pcp017_odBoxOk 7
      ⟨563, 564, 64, 40, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od7_s0_20 :
    pcp017_odBoxOk 7
      ⟨1128, 1129, 128, 40, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od7_s0_21 :
    pcp017_odBoxOk 7
      ⟨1129, 1130, 128, 40, 17, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od7_s0_22 :
    pcp017_odBoxOk 7
      ⟨4520, 4521, 512, 46, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od7_s0_23 :
    pcp017_odBoxOk 7
      ⟨9042, 9043, 1024, 46, 16, 1, false⟩ = true := by
  decide +kernel
def pcp017_od7_s0_boxes : List OddFastBox :=
  [⟨128, 129, 16, 40, 9, 1, true⟩, ⟨129, 130, 16, 40, 9, 1, true⟩, ⟨130, 131, 16, 40, 9, 1, true⟩,
   ⟨131, 132, 16, 40, 9, 1, true⟩, ⟨132, 133, 16, 40, 9, 1, true⟩, ⟨133, 134, 16, 40, 9, 1, true⟩,
   ⟨134, 135, 16, 40, 10, 1, true⟩, ⟨135, 136, 16, 40, 10, 1, true⟩,
   ⟨272, 273, 32, 40, 9, 1, false⟩, ⟨273, 274, 32, 40, 9, 1, false⟩,
   ⟨274, 275, 32, 40, 10, 1, false⟩, ⟨275, 276, 32, 40, 10, 1, false⟩,
   ⟨276, 277, 32, 40, 10, 1, false⟩, ⟨277, 278, 32, 40, 10, 1, false⟩,
   ⟨278, 279, 32, 40, 11, 1, false⟩, ⟨279, 280, 32, 40, 13, 1, false⟩,
   ⟨560, 561, 64, 40, 11, 1, false⟩, ⟨561, 562, 64, 40, 11, 1, false⟩,
   ⟨562, 563, 64, 40, 12, 1, false⟩, ⟨563, 564, 64, 40, 14, 1, false⟩,
   ⟨1128, 1129, 128, 40, 13, 1, false⟩, ⟨1129, 1130, 128, 40, 17, 1, false⟩,
   ⟨4520, 4521, 512, 46, 14, 1, false⟩, ⟨9042, 9043, 1024, 46, 16, 1, false⟩]
theorem pcp017_od7_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp017_pPos pcp017_pNeg pcp017_pPosCol pcp017_pNegCol
      10340 10368 27670 27745 20000 7 48 1 9043 1024 128 16 pcp017_od7_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp017_od7_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od7_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od7_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od7_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od7_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od7_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od7_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od7_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od7_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od7_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od7_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od7_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od7_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od7_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od7_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od7_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od7_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od7_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od7_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od7_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od7_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od7_s0_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od7_s0_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od7_s0_23 <|
  checkOddSegFast_nil (by decide)

theorem pcp017_od7_s0 :
    OnRect 10340 10368 27670 27745 20000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp017_alpha 48 1 7
        128 16 9043 1024) :=
  pcp017_oddSeg 7 128 16 (by decide) 9043 1024 (by decide)
    pcp017_od7_s0_boxes rfl pcp017_od7_s0_ok

theorem pcp017_od7_s1_0 :
    pcp017_odBoxOk 7
      ⟨9091, 9093, 1024, 46, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od7_s1_1 :
    pcp017_odBoxOk 7
      ⟨9093, 9097, 1024, 46, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od7_s1_2 :
    pcp017_odBoxOk 7
      ⟨9097, 9105, 1024, 40, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od7_s1_3 :
    pcp017_odBoxOk 7
      ⟨9105, 9121, 1024, 40, 14, 2, false⟩ = true := by
  decide +kernel
theorem pcp017_od7_s1_4 :
    pcp017_odBoxOk 7
      ⟨9121, 9137, 1024, 40, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od7_s1_5 :
    pcp017_odBoxOk 7
      ⟨9137, 9153, 1024, 40, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od7_s1_6 :
    pcp017_odBoxOk 7
      ⟨9153, 9169, 1024, 40, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od7_s1_7 :
    pcp017_odBoxOk 7
      ⟨9169, 9201, 1024, 40, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od7_s1_8 :
    pcp017_odBoxOk 7
      ⟨9201, 9233, 1024, 40, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od7_s1_9 :
    pcp017_odBoxOk 7
      ⟨9233, 9265, 1024, 39, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od7_s1_10 :
    pcp017_odBoxOk 7
      ⟨9265, 9297, 1024, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od7_s1_11 :
    pcp017_odBoxOk 7
      ⟨9297, 9329, 1024, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od7_s1_12 :
    pcp017_odBoxOk 7
      ⟨9329, 9393, 1024, 39, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od7_s1_13 :
    pcp017_odBoxOk 7
      ⟨9393, 9457, 1024, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od7_s1_14 :
    pcp017_odBoxOk 7
      ⟨9457, 9521, 1024, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od7_s1_15 :
    pcp017_odBoxOk 7
      ⟨9521, 9585, 1024, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od7_s1_16 :
    pcp017_odBoxOk 7
      ⟨9585, 9649, 1024, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od7_s1_17 :
    pcp017_odBoxOk 7
      ⟨9649, 9713, 1024, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od7_s1_18 :
    pcp017_odBoxOk 7
      ⟨9713, 9841, 1024, 39, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od7_s1_19 :
    pcp017_odBoxOk 7
      ⟨9841, 9969, 1024, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od7_s1_20 :
    pcp017_odBoxOk 7
      ⟨9969, 10097, 1024, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od7_s1_21 :
    pcp017_odBoxOk 7
      ⟨10097, 10225, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od7_s1_22 :
    pcp017_odBoxOk 7
      ⟨10225, 10353, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od7_s1_23 :
    pcp017_odBoxOk 7
      ⟨10353, 10481, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od7_s1_24 :
    pcp017_odBoxOk 7
      ⟨10481, 10609, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od7_s1_25 :
    pcp017_odBoxOk 7
      ⟨10609, 10737, 1024, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od7_s1_26 :
    pcp017_odBoxOk 7
      ⟨10737, 10865, 1024, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od7_s1_27 :
    pcp017_odBoxOk 7
      ⟨10865, 11121, 1024, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od7_s1_28 :
    pcp017_odBoxOk 7
      ⟨11121, 11377, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od7_s1_29 :
    pcp017_odBoxOk 7
      ⟨11377, 11633, 1024, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od7_s1_30 :
    pcp017_odBoxOk 7
      ⟨11633, 11889, 1024, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od7_s1_31 :
    pcp017_odBoxOk 7
      ⟨11889, 12145, 1024, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od7_s1_32 :
    pcp017_odBoxOk 7
      ⟨12145, 12401, 1024, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od7_s1_33 :
    pcp017_odBoxOk 7
      ⟨12401, 12657, 1024, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od7_s1_34 :
    pcp017_odBoxOk 7
      ⟨12657, 12913, 1024, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od7_s1_35 :
    pcp017_odBoxOk 7
      ⟨12913, 13169, 1024, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od7_s1_36 :
    pcp017_odBoxOk 7
      ⟨13169, 13425, 1024, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od7_s1_37 :
    pcp017_odBoxOk 7
      ⟨13425, 13681, 1024, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od7_s1_38 :
    pcp017_odBoxOk 7
      ⟨13681, 13937, 1024, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od7_s1_39 :
    pcp017_odBoxOk 7
      ⟨13937, 14193, 1024, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od7_s1_40 :
    pcp017_odBoxOk 7
      ⟨14193, 14705, 1024, 35, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od7_s1_41 :
    pcp017_odBoxOk 7
      ⟨14705, 15217, 1024, 34, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od7_s1_42 :
    pcp017_odBoxOk 7
      ⟨15217, 15729, 1024, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od7_s1_43 :
    pcp017_odBoxOk 7
      ⟨15729, 16241, 1024, 33, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od7_s1_44 :
    pcp017_odBoxOk 7
      ⟨16241, 16753, 1024, 33, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od7_s1_45 :
    pcp017_odBoxOk 7
      ⟨16753, 17265, 1024, 32, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od7_s1_46 :
    pcp017_odBoxOk 7
      ⟨17265, 17777, 1024, 32, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od7_s1_47 :
    pcp017_odBoxOk 7
      ⟨17777, 18289, 1024, 31, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp017_od7_s1_48 :
    pcp017_odBoxOk 7
      ⟨18289, 18801, 1024, 31, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp017_od7_s1_49 :
    pcp017_odBoxOk 7
      ⟨18801, 19313, 1024, 30, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp017_od7_s1_50 :
    pcp017_odBoxOk 7
      ⟨19313, 19825, 1024, 30, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp017_od7_s1_51 :
    pcp017_odBoxOk 7
      ⟨19825, 20337, 1024, 29, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp017_od7_s1_52 :
    pcp017_odBoxOk 7
      ⟨20337, 20849, 1024, 29, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp017_od7_s1_53 :
    pcp017_odBoxOk 7
      ⟨20849, 21361, 1024, 28, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp017_od7_s1_54 :
    pcp017_odBoxOk 7
      ⟨21361, 22385, 1024, 28, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od7_s1_55 :
    pcp017_odBoxOk 7
      ⟨22385, 23409, 1024, 27, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp017_od7_s1_56 :
    pcp017_odBoxOk 7
      ⟨23409, 24433, 1024, 26, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp017_od7_s1_57 :
    pcp017_odBoxOk 7
      ⟨24433, 25457, 1024, 25, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp017_od7_s1_58 :
    pcp017_odBoxOk 7
      ⟨25457, 26481, 1024, 24, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp017_od7_s1_59 :
    pcp017_odBoxOk 7
      ⟨26481, 27505, 1024, 23, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp017_od7_s1_60 :
    pcp017_odBoxOk 7
      ⟨27505, 28529, 1024, 22, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp017_od7_s1_61 :
    pcp017_odBoxOk 7
      ⟨28529, 29553, 1024, 21, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp017_od7_s1_62 :
    pcp017_odBoxOk 7
      ⟨29553, 30577, 1024, 20, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp017_od7_s1_63 :
    pcp017_odBoxOk 7
      ⟨30577, 31601, 1024, 19, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp017_od7_s1_64 :
    pcp017_odBoxOk 7
      ⟨31601, 33649, 1024, 18, 8, 0, false⟩ = true := by
  decide +kernel
theorem pcp017_od7_s1_65 :
    pcp017_odBoxOk 7
      ⟨33649, 35697, 1024, 16, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp017_od7_s1_66 :
    pcp017_odBoxOk 7
      ⟨35697, 37745, 1024, 14, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp017_od7_s1_67 :
    pcp017_odBoxOk 7
      ⟨37745, 39793, 1024, 12, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp017_od7_s1_68 :
    pcp017_odBoxOk 7
      ⟨39793, 41841, 1024, 10, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp017_od7_s1_69 :
    pcp017_odBoxOk 7
      ⟨41841, 43889, 1024, 8, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp017_od7_s1_70 :
    pcp017_odBoxOk 7
      ⟨43889, 45937, 1024, 6, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp017_od7_s1_71 :
    pcp017_odBoxOk 7
      ⟨45937, 49152, 1024, 4, 4, 0, false⟩ = true := by
  decide +kernel
def pcp017_od7_s1_boxes : List OddFastBox :=
  [⟨9091, 9093, 1024, 46, 14, 1, false⟩, ⟨9093, 9097, 1024, 46, 13, 1, false⟩,
   ⟨9097, 9105, 1024, 40, 13, 1, false⟩, ⟨9105, 9121, 1024, 40, 14, 2, false⟩,
   ⟨9121, 9137, 1024, 40, 12, 1, false⟩, ⟨9137, 9153, 1024, 40, 11, 1, false⟩,
   ⟨9153, 9169, 1024, 40, 10, 1, false⟩, ⟨9169, 9201, 1024, 40, 12, 1, false⟩,
   ⟨9201, 9233, 1024, 40, 10, 1, false⟩, ⟨9233, 9265, 1024, 39, 10, 1, false⟩,
   ⟨9265, 9297, 1024, 39, 9, 1, false⟩, ⟨9297, 9329, 1024, 39, 9, 1, false⟩,
   ⟨9329, 9393, 1024, 39, 11, 1, false⟩, ⟨9393, 9457, 1024, 39, 9, 1, false⟩,
   ⟨9457, 9521, 1024, 39, 9, 1, false⟩, ⟨9521, 9585, 1024, 39, 8, 1, false⟩,
   ⟨9585, 9649, 1024, 39, 8, 1, false⟩, ⟨9649, 9713, 1024, 39, 8, 1, false⟩,
   ⟨9713, 9841, 1024, 39, 12, 1, false⟩, ⟨9841, 9969, 1024, 39, 8, 1, false⟩,
   ⟨9969, 10097, 1024, 39, 8, 1, false⟩, ⟨10097, 10225, 1024, 39, 7, 1, false⟩,
   ⟨10225, 10353, 1024, 39, 7, 1, false⟩, ⟨10353, 10481, 1024, 38, 7, 1, false⟩,
   ⟨10481, 10609, 1024, 38, 7, 1, false⟩, ⟨10609, 10737, 1024, 38, 6, 1, false⟩,
   ⟨10737, 10865, 1024, 38, 6, 1, false⟩, ⟨10865, 11121, 1024, 38, 8, 1, false⟩,
   ⟨11121, 11377, 1024, 38, 7, 1, false⟩, ⟨11377, 11633, 1024, 37, 7, 1, false⟩,
   ⟨11633, 11889, 1024, 37, 6, 1, false⟩, ⟨11889, 12145, 1024, 37, 6, 1, false⟩,
   ⟨12145, 12401, 1024, 37, 6, 1, false⟩, ⟨12401, 12657, 1024, 36, 6, 1, false⟩,
   ⟨12657, 12913, 1024, 36, 6, 1, false⟩, ⟨12913, 13169, 1024, 36, 6, 1, false⟩,
   ⟨13169, 13425, 1024, 36, 6, 1, false⟩, ⟨13425, 13681, 1024, 35, 5, 1, false⟩,
   ⟨13681, 13937, 1024, 35, 5, 1, false⟩, ⟨13937, 14193, 1024, 35, 5, 1, false⟩,
   ⟨14193, 14705, 1024, 35, 8, 1, false⟩, ⟨14705, 15217, 1024, 34, 7, 1, false⟩,
   ⟨15217, 15729, 1024, 34, 6, 1, false⟩, ⟨15729, 16241, 1024, 33, 6, 1, false⟩,
   ⟨16241, 16753, 1024, 33, 6, 1, false⟩, ⟨16753, 17265, 1024, 32, 6, 1, false⟩,
   ⟨17265, 17777, 1024, 32, 6, 1, false⟩, ⟨17777, 18289, 1024, 31, 7, 0, false⟩,
   ⟨18289, 18801, 1024, 31, 6, 0, false⟩, ⟨18801, 19313, 1024, 30, 6, 0, false⟩,
   ⟨19313, 19825, 1024, 30, 5, 0, false⟩, ⟨19825, 20337, 1024, 29, 5, 0, false⟩,
   ⟨20337, 20849, 1024, 29, 5, 0, false⟩, ⟨20849, 21361, 1024, 28, 5, 0, false⟩,
   ⟨21361, 22385, 1024, 28, 7, 1, false⟩, ⟨22385, 23409, 1024, 27, 7, 0, false⟩,
   ⟨23409, 24433, 1024, 26, 6, 0, false⟩, ⟨24433, 25457, 1024, 25, 6, 0, false⟩,
   ⟨25457, 26481, 1024, 24, 5, 0, false⟩, ⟨26481, 27505, 1024, 23, 5, 0, false⟩,
   ⟨27505, 28529, 1024, 22, 5, 0, false⟩, ⟨28529, 29553, 1024, 21, 5, 0, false⟩,
   ⟨29553, 30577, 1024, 20, 4, 0, false⟩, ⟨30577, 31601, 1024, 19, 4, 0, false⟩,
   ⟨31601, 33649, 1024, 18, 8, 0, false⟩, ⟨33649, 35697, 1024, 16, 6, 0, false⟩,
   ⟨35697, 37745, 1024, 14, 6, 0, false⟩, ⟨37745, 39793, 1024, 12, 5, 0, false⟩,
   ⟨39793, 41841, 1024, 10, 5, 0, false⟩, ⟨41841, 43889, 1024, 8, 5, 0, false⟩,
   ⟨43889, 45937, 1024, 6, 4, 0, false⟩, ⟨45937, 49152, 1024, 4, 4, 0, false⟩]
theorem pcp017_od7_s1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp017_pPos pcp017_pNeg pcp017_pPosCol pcp017_pNegCol
      10340 10368 27670 27745 20000 7 48 1 49152 1024 9091 1024 pcp017_od7_s1_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp017_od7_s1_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od7_s1_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od7_s1_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od7_s1_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od7_s1_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od7_s1_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od7_s1_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od7_s1_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od7_s1_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od7_s1_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od7_s1_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od7_s1_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od7_s1_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od7_s1_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od7_s1_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od7_s1_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od7_s1_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od7_s1_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od7_s1_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od7_s1_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od7_s1_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od7_s1_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od7_s1_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od7_s1_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od7_s1_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od7_s1_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od7_s1_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od7_s1_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od7_s1_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od7_s1_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od7_s1_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od7_s1_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od7_s1_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od7_s1_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od7_s1_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od7_s1_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od7_s1_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od7_s1_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od7_s1_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od7_s1_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od7_s1_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od7_s1_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od7_s1_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od7_s1_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od7_s1_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od7_s1_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od7_s1_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od7_s1_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od7_s1_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od7_s1_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od7_s1_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od7_s1_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od7_s1_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od7_s1_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od7_s1_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od7_s1_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od7_s1_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od7_s1_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od7_s1_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od7_s1_59 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od7_s1_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od7_s1_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od7_s1_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od7_s1_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od7_s1_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od7_s1_65 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od7_s1_66 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od7_s1_67 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od7_s1_68 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od7_s1_69 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od7_s1_70 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od7_s1_71 <|
  checkOddSegFast_nil (by decide)

theorem pcp017_od7_s1 :
    OnRect 10340 10368 27670 27745 20000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp017_alpha 48 1 7
        9091 1024 49152 1024) :=
  pcp017_oddSeg 7 9091 1024 (by decide) 49152 1024 (by decide)
    pcp017_od7_s1_boxes rfl pcp017_od7_s1_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
