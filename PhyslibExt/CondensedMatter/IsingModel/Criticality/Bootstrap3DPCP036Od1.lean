/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP036Core

/-!
# Parent Odd Continuum Chunk 1 for `[103/200,517/1000]x[176/125,141/100]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp036_od1_s0_0 :
    pcp036_odBoxOk 1
      ⟨16, 17, 8, 46, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp036_od1_s0_1 :
    pcp036_odBoxOk 1
      ⟨17, 18, 8, 46, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp036_od1_s0_2 :
    pcp036_odBoxOk 1
      ⟨18, 19, 8, 46, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp036_od1_s0_3 :
    pcp036_odBoxOk 1
      ⟨19, 20, 8, 46, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp036_od1_s0_4 :
    pcp036_odBoxOk 1
      ⟨40, 41, 16, 46, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp036_od1_s0_5 :
    pcp036_odBoxOk 1
      ⟨41, 42, 16, 46, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp036_od1_s0_6 :
    pcp036_odBoxOk 1
      ⟨42, 43, 16, 46, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp036_od1_s0_7 :
    pcp036_odBoxOk 1
      ⟨43, 44, 16, 46, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp036_od1_s0_8 :
    pcp036_odBoxOk 1
      ⟨44, 45, 16, 46, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp036_od1_s0_9 :
    pcp036_odBoxOk 1
      ⟨90, 91, 32, 46, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp036_od1_s0_10 :
    pcp036_odBoxOk 1
      ⟨91, 92, 32, 46, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp036_od1_s0_11 :
    pcp036_odBoxOk 1
      ⟨92, 93, 32, 46, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp036_od1_s0_12 :
    pcp036_odBoxOk 1
      ⟨93, 94, 32, 46, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp036_od1_s0_13 :
    pcp036_odBoxOk 1
      ⟨94, 95, 32, 46, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp036_od1_s0_14 :
    pcp036_odBoxOk 1
      ⟨95, 96, 32, 46, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp036_od1_s0_15 :
    pcp036_odBoxOk 1
      ⟨96, 97, 32, 45, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp036_od1_s0_16 :
    pcp036_odBoxOk 1
      ⟨97, 98, 32, 45, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp036_od1_s0_17 :
    pcp036_odBoxOk 1
      ⟨196, 197, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp036_od1_s0_18 :
    pcp036_odBoxOk 1
      ⟨197, 198, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp036_od1_s0_19 :
    pcp036_odBoxOk 1
      ⟨198, 199, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp036_od1_s0_20 :
    pcp036_odBoxOk 1
      ⟨199, 200, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp036_od1_s0_21 :
    pcp036_odBoxOk 1
      ⟨200, 201, 64, 45, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp036_od1_s0_22 :
    pcp036_odBoxOk 1
      ⟨402, 403, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp036_od1_s0_23 :
    pcp036_odBoxOk 1
      ⟨806, 807, 256, 51, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp036_od1_s0_24 :
    pcp036_odBoxOk 1
      ⟨807, 808, 256, 51, 17, 1, false⟩ = true := by
  decide +kernel
theorem pcp036_od1_s0_25 :
    pcp036_odBoxOk 1
      ⟨3232, 3233, 1024, 51, 18, 2, false⟩ = true := by
  decide +kernel
def pcp036_od1_s0_boxes : List OddFastBox :=
  [⟨16, 17, 8, 46, 9, 1, true⟩, ⟨17, 18, 8, 46, 9, 1, true⟩, ⟨18, 19, 8, 46, 10, 1, true⟩,
   ⟨19, 20, 8, 46, 11, 1, true⟩, ⟨40, 41, 16, 46, 11, 1, false⟩, ⟨41, 42, 16, 46, 11, 1, false⟩,
   ⟨42, 43, 16, 46, 11, 1, false⟩, ⟨43, 44, 16, 46, 12, 1, false⟩, ⟨44, 45, 16, 46, 13, 1, false⟩,
   ⟨90, 91, 32, 46, 10, 1, false⟩, ⟨91, 92, 32, 46, 10, 1, false⟩, ⟨92, 93, 32, 46, 11, 1, false⟩,
   ⟨93, 94, 32, 46, 11, 1, false⟩, ⟨94, 95, 32, 46, 11, 1, false⟩, ⟨95, 96, 32, 46, 12, 1, false⟩,
   ⟨96, 97, 32, 45, 12, 1, false⟩, ⟨97, 98, 32, 45, 13, 1, false⟩,
   ⟨196, 197, 64, 45, 12, 1, false⟩, ⟨197, 198, 64, 45, 12, 1, false⟩,
   ⟨198, 199, 64, 45, 13, 1, false⟩, ⟨199, 200, 64, 45, 13, 1, false⟩,
   ⟨200, 201, 64, 45, 14, 1, false⟩, ⟨402, 403, 128, 45, 14, 1, false⟩,
   ⟨806, 807, 256, 51, 14, 1, false⟩, ⟨807, 808, 256, 51, 17, 1, false⟩,
   ⟨3232, 3233, 1024, 51, 18, 2, false⟩]
theorem pcp036_od1_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp036_pPos pcp036_pNeg pcp036_pPosCol pcp036_pNegCol
      515 517 1408 1410 1000 1 48 1 3233 1024 16 8 pcp036_od1_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp036_od1_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od1_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od1_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od1_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od1_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od1_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od1_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od1_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od1_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od1_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od1_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od1_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od1_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od1_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od1_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od1_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od1_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od1_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od1_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od1_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od1_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od1_s0_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od1_s0_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od1_s0_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od1_s0_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od1_s0_25 <|
  checkOddSegFast_nil (by decide)

theorem pcp036_od1_s0 :
    OnRect 515 517 1408 1410 1000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp036_alpha 48 1 1
        16 8 3233 1024) :=
  pcp036_oddSeg 1 16 8 (by decide) 3233 1024 (by decide)
    pcp036_od1_s0_boxes rfl pcp036_od1_s0_ok

theorem pcp036_od1_s1_0 :
    pcp036_odBoxOk 1
      ⟨3345, 3347, 1024, 51, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp036_od1_s1_1 :
    pcp036_odBoxOk 1
      ⟨3347, 3351, 1024, 51, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp036_od1_s1_2 :
    pcp036_odBoxOk 1
      ⟨3351, 3359, 1024, 45, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp036_od1_s1_3 :
    pcp036_odBoxOk 1
      ⟨3359, 3375, 1024, 45, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp036_od1_s1_4 :
    pcp036_odBoxOk 1
      ⟨3375, 3391, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp036_od1_s1_5 :
    pcp036_odBoxOk 1
      ⟨3391, 3407, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp036_od1_s1_6 :
    pcp036_odBoxOk 1
      ⟨3407, 3423, 1024, 45, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp036_od1_s1_7 :
    pcp036_odBoxOk 1
      ⟨3423, 3455, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp036_od1_s1_8 :
    pcp036_odBoxOk 1
      ⟨3455, 3487, 1024, 45, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp036_od1_s1_9 :
    pcp036_odBoxOk 1
      ⟨3487, 3519, 1024, 45, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp036_od1_s1_10 :
    pcp036_odBoxOk 1
      ⟨3519, 3551, 1024, 45, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp036_od1_s1_11 :
    pcp036_odBoxOk 1
      ⟨3551, 3583, 1024, 45, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp036_od1_s1_12 :
    pcp036_odBoxOk 1
      ⟨3583, 3615, 1024, 45, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp036_od1_s1_13 :
    pcp036_odBoxOk 1
      ⟨3615, 3647, 1024, 45, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp036_od1_s1_14 :
    pcp036_odBoxOk 1
      ⟨3647, 3711, 1024, 45, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp036_od1_s1_15 :
    pcp036_odBoxOk 1
      ⟨3711, 3775, 1024, 45, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp036_od1_s1_16 :
    pcp036_odBoxOk 1
      ⟨3775, 3839, 1024, 45, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp036_od1_s1_17 :
    pcp036_odBoxOk 1
      ⟨3839, 3903, 1024, 45, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp036_od1_s1_18 :
    pcp036_odBoxOk 1
      ⟨3903, 3967, 1024, 45, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp036_od1_s1_19 :
    pcp036_odBoxOk 1
      ⟨3967, 4031, 1024, 45, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp036_od1_s1_20 :
    pcp036_odBoxOk 1
      ⟨4031, 4095, 1024, 45, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp036_od1_s1_21 :
    pcp036_odBoxOk 1
      ⟨4095, 4159, 1024, 45, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp036_od1_s1_22 :
    pcp036_odBoxOk 1
      ⟨4159, 4223, 1024, 44, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp036_od1_s1_23 :
    pcp036_odBoxOk 1
      ⟨4223, 4287, 1024, 44, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp036_od1_s1_24 :
    pcp036_odBoxOk 1
      ⟨4287, 4351, 1024, 44, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp036_od1_s1_25 :
    pcp036_odBoxOk 1
      ⟨4351, 4415, 1024, 44, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp036_od1_s1_26 :
    pcp036_odBoxOk 1
      ⟨4415, 4543, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp036_od1_s1_27 :
    pcp036_odBoxOk 1
      ⟨4543, 4671, 1024, 44, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp036_od1_s1_28 :
    pcp036_odBoxOk 1
      ⟨4671, 4799, 1024, 44, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp036_od1_s1_29 :
    pcp036_odBoxOk 1
      ⟨4799, 4927, 1024, 44, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp036_od1_s1_30 :
    pcp036_odBoxOk 1
      ⟨4927, 5055, 1024, 44, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp036_od1_s1_31 :
    pcp036_odBoxOk 1
      ⟨5055, 5183, 1024, 44, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp036_od1_s1_32 :
    pcp036_odBoxOk 1
      ⟨5183, 5311, 1024, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp036_od1_s1_33 :
    pcp036_odBoxOk 1
      ⟨5311, 5439, 1024, 43, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp036_od1_s1_34 :
    pcp036_odBoxOk 1
      ⟨5439, 5567, 1024, 43, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp036_od1_s1_35 :
    pcp036_odBoxOk 1
      ⟨5567, 5695, 1024, 43, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp036_od1_s1_36 :
    pcp036_odBoxOk 1
      ⟨5695, 5823, 1024, 43, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp036_od1_s1_37 :
    pcp036_odBoxOk 1
      ⟨5823, 6079, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp036_od1_s1_38 :
    pcp036_odBoxOk 1
      ⟨6079, 6335, 1024, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp036_od1_s1_39 :
    pcp036_odBoxOk 1
      ⟨6335, 6591, 1024, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp036_od1_s1_40 :
    pcp036_odBoxOk 1
      ⟨6591, 6847, 1024, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp036_od1_s1_41 :
    pcp036_odBoxOk 1
      ⟨6847, 7103, 1024, 42, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp036_od1_s1_42 :
    pcp036_odBoxOk 1
      ⟨7103, 7359, 1024, 42, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp036_od1_s1_43 :
    pcp036_odBoxOk 1
      ⟨7359, 7615, 1024, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp036_od1_s1_44 :
    pcp036_odBoxOk 1
      ⟨7615, 7871, 1024, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp036_od1_s1_45 :
    pcp036_odBoxOk 1
      ⟨7871, 8127, 1024, 41, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp036_od1_s1_46 :
    pcp036_odBoxOk 1
      ⟨8127, 8383, 1024, 41, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp036_od1_s1_47 :
    pcp036_odBoxOk 1
      ⟨8383, 8639, 1024, 40, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp036_od1_s1_48 :
    pcp036_odBoxOk 1
      ⟨8639, 8895, 1024, 40, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp036_od1_s1_49 :
    pcp036_odBoxOk 1
      ⟨8895, 9151, 1024, 40, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp036_od1_s1_50 :
    pcp036_odBoxOk 1
      ⟨9151, 9407, 1024, 40, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp036_od1_s1_51 :
    pcp036_odBoxOk 1
      ⟨9407, 9919, 1024, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp036_od1_s1_52 :
    pcp036_odBoxOk 1
      ⟨9919, 10431, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp036_od1_s1_53 :
    pcp036_odBoxOk 1
      ⟨10431, 10943, 1024, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp036_od1_s1_54 :
    pcp036_odBoxOk 1
      ⟨10943, 11455, 1024, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp036_od1_s1_55 :
    pcp036_odBoxOk 1
      ⟨11455, 11967, 1024, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp036_od1_s1_56 :
    pcp036_odBoxOk 1
      ⟨11967, 12479, 1024, 37, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp036_od1_s1_57 :
    pcp036_odBoxOk 1
      ⟨12479, 12991, 1024, 36, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp036_od1_s1_58 :
    pcp036_odBoxOk 1
      ⟨12991, 13503, 1024, 36, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp036_od1_s1_59 :
    pcp036_odBoxOk 1
      ⟨13503, 14015, 1024, 35, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp036_od1_s1_60 :
    pcp036_odBoxOk 1
      ⟨14015, 14527, 1024, 35, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp036_od1_s1_61 :
    pcp036_odBoxOk 1
      ⟨14527, 15039, 1024, 34, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp036_od1_s1_62 :
    pcp036_odBoxOk 1
      ⟨15039, 16063, 1024, 34, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp036_od1_s1_63 :
    pcp036_odBoxOk 1
      ⟨16063, 17087, 1024, 33, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp036_od1_s1_64 :
    pcp036_odBoxOk 1
      ⟨17087, 18111, 1024, 32, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp036_od1_s1_65 :
    pcp036_odBoxOk 1
      ⟨18111, 19135, 1024, 31, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp036_od1_s1_66 :
    pcp036_odBoxOk 1
      ⟨19135, 20159, 1024, 30, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp036_od1_s1_67 :
    pcp036_odBoxOk 1
      ⟨20159, 21183, 1024, 29, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp036_od1_s1_68 :
    pcp036_odBoxOk 1
      ⟨21183, 22207, 1024, 28, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp036_od1_s1_69 :
    pcp036_odBoxOk 1
      ⟨22207, 23231, 1024, 27, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp036_od1_s1_70 :
    pcp036_odBoxOk 1
      ⟨23231, 24255, 1024, 26, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp036_od1_s1_71 :
    pcp036_odBoxOk 1
      ⟨24255, 26303, 1024, 25, 9, 0, false⟩ = true := by
  decide +kernel
theorem pcp036_od1_s1_72 :
    pcp036_odBoxOk 1
      ⟨26303, 28351, 1024, 23, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp036_od1_s1_73 :
    pcp036_odBoxOk 1
      ⟨28351, 30399, 1024, 21, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp036_od1_s1_74 :
    pcp036_odBoxOk 1
      ⟨30399, 32447, 1024, 19, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp036_od1_s1_75 :
    pcp036_odBoxOk 1
      ⟨32447, 34495, 1024, 17, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp036_od1_s1_76 :
    pcp036_odBoxOk 1
      ⟨34495, 36543, 1024, 15, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp036_od1_s1_77 :
    pcp036_odBoxOk 1
      ⟨36543, 38591, 1024, 13, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp036_od1_s1_78 :
    pcp036_odBoxOk 1
      ⟨38591, 40639, 1024, 11, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp036_od1_s1_79 :
    pcp036_odBoxOk 1
      ⟨40639, 42687, 1024, 9, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp036_od1_s1_80 :
    pcp036_odBoxOk 1
      ⟨42687, 46783, 1024, 7, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp036_od1_s1_81 :
    pcp036_odBoxOk 1
      ⟨46783, 49152, 1024, 3, 3, 0, false⟩ = true := by
  decide +kernel
def pcp036_od1_s1_boxes_c0 : List OddFastBox :=
  [⟨3345, 3347, 1024, 51, 14, 1, false⟩, ⟨3347, 3351, 1024, 51, 14, 1, false⟩,
   ⟨3351, 3359, 1024, 45, 14, 1, false⟩, ⟨3359, 3375, 1024, 45, 14, 1, false⟩,
   ⟨3375, 3391, 1024, 45, 13, 1, false⟩, ⟨3391, 3407, 1024, 45, 13, 1, false⟩,
   ⟨3407, 3423, 1024, 45, 12, 1, false⟩, ⟨3423, 3455, 1024, 45, 13, 1, false⟩,
   ⟨3455, 3487, 1024, 45, 12, 1, false⟩, ⟨3487, 3519, 1024, 45, 12, 1, false⟩,
   ⟨3519, 3551, 1024, 45, 11, 1, false⟩, ⟨3551, 3583, 1024, 45, 11, 1, false⟩,
   ⟨3583, 3615, 1024, 45, 11, 1, false⟩, ⟨3615, 3647, 1024, 45, 11, 1, false⟩,
   ⟨3647, 3711, 1024, 45, 12, 1, false⟩, ⟨3711, 3775, 1024, 45, 11, 1, false⟩,
   ⟨3775, 3839, 1024, 45, 11, 1, false⟩, ⟨3839, 3903, 1024, 45, 11, 1, false⟩,
   ⟨3903, 3967, 1024, 45, 10, 1, false⟩, ⟨3967, 4031, 1024, 45, 10, 1, false⟩,
   ⟨4031, 4095, 1024, 45, 10, 1, false⟩, ⟨4095, 4159, 1024, 45, 10, 1, false⟩,
   ⟨4159, 4223, 1024, 44, 10, 1, false⟩, ⟨4223, 4287, 1024, 44, 10, 1, false⟩,
   ⟨4287, 4351, 1024, 44, 9, 1, false⟩, ⟨4351, 4415, 1024, 44, 9, 1, false⟩,
   ⟨4415, 4543, 1024, 44, 11, 1, false⟩, ⟨4543, 4671, 1024, 44, 10, 1, false⟩,
   ⟨4671, 4799, 1024, 44, 10, 1, false⟩, ⟨4799, 4927, 1024, 44, 10, 1, false⟩,
   ⟨4927, 5055, 1024, 44, 9, 1, false⟩, ⟨5055, 5183, 1024, 44, 9, 1, false⟩,
   ⟨5183, 5311, 1024, 43, 9, 1, false⟩, ⟨5311, 5439, 1024, 43, 8, 1, false⟩,
   ⟨5439, 5567, 1024, 43, 8, 1, false⟩, ⟨5567, 5695, 1024, 43, 8, 1, false⟩,
   ⟨5695, 5823, 1024, 43, 8, 1, false⟩, ⟨5823, 6079, 1024, 43, 11, 1, false⟩,
   ⟨6079, 6335, 1024, 43, 9, 1, false⟩, ⟨6335, 6591, 1024, 42, 8, 1, false⟩,
   ⟨6591, 6847, 1024, 42, 8, 1, false⟩, ⟨6847, 7103, 1024, 42, 7, 1, false⟩,
   ⟨7103, 7359, 1024, 42, 7, 1, false⟩, ⟨7359, 7615, 1024, 41, 7, 1, false⟩,
   ⟨7615, 7871, 1024, 41, 7, 1, false⟩, ⟨7871, 8127, 1024, 41, 6, 1, false⟩,
   ⟨8127, 8383, 1024, 41, 6, 1, false⟩, ⟨8383, 8639, 1024, 40, 6, 1, false⟩,
   ⟨8639, 8895, 1024, 40, 6, 1, false⟩, ⟨8895, 9151, 1024, 40, 6, 1, false⟩,
   ⟨9151, 9407, 1024, 40, 5, 1, false⟩, ⟨9407, 9919, 1024, 39, 8, 1, false⟩,
   ⟨9919, 10431, 1024, 39, 7, 1, false⟩, ⟨10431, 10943, 1024, 38, 6, 1, false⟩,
   ⟨10943, 11455, 1024, 38, 6, 1, false⟩, ⟨11455, 11967, 1024, 37, 6, 1, false⟩,
   ⟨11967, 12479, 1024, 37, 7, 0, false⟩, ⟨12479, 12991, 1024, 36, 6, 0, false⟩,
   ⟨12991, 13503, 1024, 36, 6, 0, false⟩, ⟨13503, 14015, 1024, 35, 5, 0, false⟩]
def pcp036_od1_s1_boxes_c1 : List OddFastBox :=
  [⟨14015, 14527, 1024, 35, 5, 0, false⟩, ⟨14527, 15039, 1024, 34, 5, 0, false⟩,
   ⟨15039, 16063, 1024, 34, 7, 1, false⟩, ⟨16063, 17087, 1024, 33, 7, 0, false⟩,
   ⟨17087, 18111, 1024, 32, 6, 0, false⟩, ⟨18111, 19135, 1024, 31, 5, 0, false⟩,
   ⟨19135, 20159, 1024, 30, 5, 0, false⟩, ⟨20159, 21183, 1024, 29, 5, 0, false⟩,
   ⟨21183, 22207, 1024, 28, 4, 0, false⟩, ⟨22207, 23231, 1024, 27, 4, 0, false⟩,
   ⟨23231, 24255, 1024, 26, 4, 0, false⟩, ⟨24255, 26303, 1024, 25, 9, 0, false⟩,
   ⟨26303, 28351, 1024, 23, 6, 0, false⟩, ⟨28351, 30399, 1024, 21, 5, 0, false⟩,
   ⟨30399, 32447, 1024, 19, 5, 0, false⟩, ⟨32447, 34495, 1024, 17, 5, 0, false⟩,
   ⟨34495, 36543, 1024, 15, 4, 0, false⟩, ⟨36543, 38591, 1024, 13, 4, 0, false⟩,
   ⟨38591, 40639, 1024, 11, 4, 0, false⟩, ⟨40639, 42687, 1024, 9, 4, 0, false⟩,
   ⟨42687, 46783, 1024, 7, 6, 0, false⟩, ⟨46783, 49152, 1024, 3, 3, 0, false⟩]
def pcp036_od1_s1_boxes : List OddFastBox :=
  pcp036_od1_s1_boxes_c0 ++ pcp036_od1_s1_boxes_c1
private theorem pcp036_od1_s1_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp036_pPos pcp036_pNeg pcp036_pPosCol pcp036_pNegCol
      515 517 1408 1410 1000 1 48 1 49152 1024
      14015 1024 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp036_pPos pcp036_pNeg pcp036_pPosCol pcp036_pNegCol
      515 517 1408 1410 1000 1 48 1 49152 1024
      3345 1024 (pcp036_od1_s1_boxes_c0 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp036_od1_s1_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od1_s1_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od1_s1_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od1_s1_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od1_s1_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od1_s1_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od1_s1_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od1_s1_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od1_s1_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od1_s1_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od1_s1_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od1_s1_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od1_s1_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od1_s1_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od1_s1_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od1_s1_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od1_s1_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od1_s1_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od1_s1_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od1_s1_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od1_s1_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od1_s1_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od1_s1_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od1_s1_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od1_s1_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od1_s1_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od1_s1_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od1_s1_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od1_s1_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od1_s1_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od1_s1_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od1_s1_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od1_s1_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od1_s1_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od1_s1_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od1_s1_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od1_s1_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od1_s1_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od1_s1_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od1_s1_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od1_s1_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od1_s1_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od1_s1_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od1_s1_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od1_s1_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od1_s1_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od1_s1_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od1_s1_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od1_s1_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od1_s1_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od1_s1_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od1_s1_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od1_s1_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od1_s1_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od1_s1_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od1_s1_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od1_s1_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od1_s1_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od1_s1_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od1_s1_59 <|
  hr
private theorem pcp036_od1_s1_ok_last :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp036_pPos pcp036_pNeg pcp036_pPosCol pcp036_pNegCol
      515 517 1408 1410 1000 1 48 1 49152 1024
      14015 1024 pcp036_od1_s1_boxes_c1 = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp036_od1_s1_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od1_s1_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od1_s1_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od1_s1_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od1_s1_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od1_s1_65 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od1_s1_66 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od1_s1_67 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od1_s1_68 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od1_s1_69 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od1_s1_70 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od1_s1_71 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od1_s1_72 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od1_s1_73 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od1_s1_74 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od1_s1_75 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od1_s1_76 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od1_s1_77 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od1_s1_78 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od1_s1_79 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od1_s1_80 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od1_s1_81 <|
  checkOddSegFast_nil (by decide)
theorem pcp036_od1_s1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp036_pPos pcp036_pNeg pcp036_pPosCol pcp036_pNegCol
      515 517 1408 1410 1000 1 48 1 49152 1024
      3345 1024 pcp036_od1_s1_boxes = true :=
  pcp036_od1_s1_ok_s0 <|
  pcp036_od1_s1_ok_last

theorem pcp036_od1_s1 :
    OnRect 515 517 1408 1410 1000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp036_alpha 48 1 1
        3345 1024 49152 1024) :=
  pcp036_oddSeg 1 3345 1024 (by decide) 49152 1024 (by decide)
    pcp036_od1_s1_boxes rfl pcp036_od1_s1_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
