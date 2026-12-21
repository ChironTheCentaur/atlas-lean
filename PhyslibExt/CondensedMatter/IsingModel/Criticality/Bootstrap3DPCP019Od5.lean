/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP019Core

/-!
# Parent Odd Continuum Chunk 5 for `[1027/2000,103/200]x[517/400,521/400]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp019_od5_s0_0 :
    pcp019_odBoxOk 5
      ⟨96, 97, 16, 42, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp019_od5_s0_1 :
    pcp019_odBoxOk 5
      ⟨97, 98, 16, 42, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp019_od5_s0_2 :
    pcp019_odBoxOk 5
      ⟨98, 99, 16, 42, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp019_od5_s0_3 :
    pcp019_odBoxOk 5
      ⟨198, 199, 32, 42, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp019_od5_s0_4 :
    pcp019_odBoxOk 5
      ⟨199, 200, 32, 42, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp019_od5_s0_5 :
    pcp019_odBoxOk 5
      ⟨200, 201, 32, 42, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp019_od5_s0_6 :
    pcp019_odBoxOk 5
      ⟨402, 403, 64, 42, 15, 1, true⟩ = true := by
  decide +kernel
theorem pcp019_od5_s0_7 :
    pcp019_odBoxOk 5
      ⟨1612, 1613, 256, 48, 13, 4, true⟩ = true := by
  decide +kernel
theorem pcp019_od5_s0_8 :
    pcp019_odBoxOk 5
      ⟨3226, 3227, 512, 48, 14, 4, true⟩ = true := by
  decide +kernel
def pcp019_od5_s0_boxes : List OddFastBox :=
  [⟨96, 97, 16, 42, 9, 1, true⟩, ⟨97, 98, 16, 42, 10, 1, true⟩, ⟨98, 99, 16, 42, 11, 1, true⟩,
   ⟨198, 199, 32, 42, 10, 1, true⟩, ⟨199, 200, 32, 42, 11, 1, true⟩,
   ⟨200, 201, 32, 42, 13, 1, true⟩, ⟨402, 403, 64, 42, 15, 1, true⟩,
   ⟨1612, 1613, 256, 48, 13, 4, true⟩, ⟨3226, 3227, 512, 48, 14, 4, true⟩]
theorem pcp019_od5_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp019_pPos pcp019_pNeg pcp019_pPosCol pcp019_pNegCol
      1027 1030 2585 2605 2000 5 48 1 3227 512 96 16 pcp019_od5_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp019_od5_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od5_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od5_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od5_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od5_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od5_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od5_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od5_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od5_s0_8 <|
  checkOddSegFast_nil (by decide)

theorem pcp019_od5_s0 :
    OnRect 1027 1030 2585 2605 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp019_alpha 48 1 5
        96 16 3227 512) :=
  pcp019_oddSeg 5 96 16 (by decide) 3227 512 (by decide)
    pcp019_od5_s0_boxes rfl pcp019_od5_s0_ok

theorem pcp019_od5_s1_0 :
    pcp019_odBoxOk 5
      ⟨3715, 3717, 512, 47, 14, 2, false⟩ = true := by
  decide +kernel
theorem pcp019_od5_s1_1 :
    pcp019_odBoxOk 5
      ⟨3717, 3721, 512, 41, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp019_od5_s1_2 :
    pcp019_odBoxOk 5
      ⟨3721, 3729, 512, 41, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp019_od5_s1_3 :
    pcp019_odBoxOk 5
      ⟨3729, 3737, 512, 41, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp019_od5_s1_4 :
    pcp019_odBoxOk 5
      ⟨3737, 3753, 512, 41, 14, 2, false⟩ = true := by
  decide +kernel
theorem pcp019_od5_s1_5 :
    pcp019_odBoxOk 5
      ⟨3753, 3769, 512, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp019_od5_s1_6 :
    pcp019_odBoxOk 5
      ⟨3769, 3785, 512, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp019_od5_s1_7 :
    pcp019_odBoxOk 5
      ⟨3785, 3801, 512, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp019_od5_s1_8 :
    pcp019_odBoxOk 5
      ⟨3801, 3817, 512, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp019_od5_s1_9 :
    pcp019_odBoxOk 5
      ⟨3817, 3833, 512, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp019_od5_s1_10 :
    pcp019_odBoxOk 5
      ⟨3833, 3865, 512, 41, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp019_od5_s1_11 :
    pcp019_odBoxOk 5
      ⟨3865, 3897, 512, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp019_od5_s1_12 :
    pcp019_odBoxOk 5
      ⟨3897, 3929, 512, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp019_od5_s1_13 :
    pcp019_odBoxOk 5
      ⟨3929, 3961, 512, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp019_od5_s1_14 :
    pcp019_odBoxOk 5
      ⟨3961, 3993, 512, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp019_od5_s1_15 :
    pcp019_odBoxOk 5
      ⟨3993, 4025, 512, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp019_od5_s1_16 :
    pcp019_odBoxOk 5
      ⟨4025, 4057, 512, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp019_od5_s1_17 :
    pcp019_odBoxOk 5
      ⟨4057, 4089, 512, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp019_od5_s1_18 :
    pcp019_odBoxOk 5
      ⟨4089, 4121, 512, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp019_od5_s1_19 :
    pcp019_odBoxOk 5
      ⟨4121, 4185, 512, 40, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp019_od5_s1_20 :
    pcp019_odBoxOk 5
      ⟨4185, 4249, 512, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp019_od5_s1_21 :
    pcp019_odBoxOk 5
      ⟨4249, 4313, 512, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp019_od5_s1_22 :
    pcp019_odBoxOk 5
      ⟨4313, 4377, 512, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp019_od5_s1_23 :
    pcp019_odBoxOk 5
      ⟨4377, 4441, 512, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp019_od5_s1_24 :
    pcp019_odBoxOk 5
      ⟨4441, 4505, 512, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp019_od5_s1_25 :
    pcp019_odBoxOk 5
      ⟨4505, 4569, 512, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp019_od5_s1_26 :
    pcp019_odBoxOk 5
      ⟨4569, 4633, 512, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp019_od5_s1_27 :
    pcp019_odBoxOk 5
      ⟨4633, 4697, 512, 39, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp019_od5_s1_28 :
    pcp019_odBoxOk 5
      ⟨4697, 4761, 512, 39, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp019_od5_s1_29 :
    pcp019_odBoxOk 5
      ⟨4761, 4825, 512, 39, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp019_od5_s1_30 :
    pcp019_odBoxOk 5
      ⟨4825, 4953, 512, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp019_od5_s1_31 :
    pcp019_odBoxOk 5
      ⟨4953, 5081, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp019_od5_s1_32 :
    pcp019_odBoxOk 5
      ⟨5081, 5209, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp019_od5_s1_33 :
    pcp019_odBoxOk 5
      ⟨5209, 5337, 512, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp019_od5_s1_34 :
    pcp019_odBoxOk 5
      ⟨5337, 5465, 512, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp019_od5_s1_35 :
    pcp019_odBoxOk 5
      ⟨5465, 5593, 512, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp019_od5_s1_36 :
    pcp019_odBoxOk 5
      ⟨5593, 5721, 512, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp019_od5_s1_37 :
    pcp019_odBoxOk 5
      ⟨5721, 5849, 512, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp019_od5_s1_38 :
    pcp019_odBoxOk 5
      ⟨5849, 5977, 512, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp019_od5_s1_39 :
    pcp019_odBoxOk 5
      ⟨5977, 6105, 512, 37, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp019_od5_s1_40 :
    pcp019_odBoxOk 5
      ⟨6105, 6233, 512, 37, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp019_od5_s1_41 :
    pcp019_odBoxOk 5
      ⟨6233, 6361, 512, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp019_od5_s1_42 :
    pcp019_odBoxOk 5
      ⟨6361, 6489, 512, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp019_od5_s1_43 :
    pcp019_odBoxOk 5
      ⟨6489, 6617, 512, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp019_od5_s1_44 :
    pcp019_odBoxOk 5
      ⟨6617, 6873, 512, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp019_od5_s1_45 :
    pcp019_odBoxOk 5
      ⟨6873, 7129, 512, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp019_od5_s1_46 :
    pcp019_odBoxOk 5
      ⟨7129, 7385, 512, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp019_od5_s1_47 :
    pcp019_odBoxOk 5
      ⟨7385, 7641, 512, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp019_od5_s1_48 :
    pcp019_odBoxOk 5
      ⟨7641, 7897, 512, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp019_od5_s1_49 :
    pcp019_odBoxOk 5
      ⟨7897, 8153, 512, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp019_od5_s1_50 :
    pcp019_odBoxOk 5
      ⟨8153, 8409, 512, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp019_od5_s1_51 :
    pcp019_odBoxOk 5
      ⟨8409, 8665, 512, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp019_od5_s1_52 :
    pcp019_odBoxOk 5
      ⟨8665, 8921, 512, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp019_od5_s1_53 :
    pcp019_odBoxOk 5
      ⟨8921, 9177, 512, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp019_od5_s1_54 :
    pcp019_odBoxOk 5
      ⟨9177, 9433, 512, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp019_od5_s1_55 :
    pcp019_odBoxOk 5
      ⟨9433, 9689, 512, 30, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp019_od5_s1_56 :
    pcp019_odBoxOk 5
      ⟨9689, 9945, 512, 30, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp019_od5_s1_57 :
    pcp019_odBoxOk 5
      ⟨9945, 10457, 512, 29, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp019_od5_s1_58 :
    pcp019_odBoxOk 5
      ⟨10457, 10969, 512, 28, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp019_od5_s1_59 :
    pcp019_odBoxOk 5
      ⟨10969, 11481, 512, 27, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp019_od5_s1_60 :
    pcp019_odBoxOk 5
      ⟨11481, 11993, 512, 26, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp019_od5_s1_61 :
    pcp019_odBoxOk 5
      ⟨11993, 12505, 512, 25, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp019_od5_s1_62 :
    pcp019_odBoxOk 5
      ⟨12505, 13017, 512, 24, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp019_od5_s1_63 :
    pcp019_odBoxOk 5
      ⟨13017, 13529, 512, 23, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp019_od5_s1_64 :
    pcp019_odBoxOk 5
      ⟨13529, 14041, 512, 22, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp019_od5_s1_65 :
    pcp019_odBoxOk 5
      ⟨14041, 14553, 512, 21, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp019_od5_s1_66 :
    pcp019_odBoxOk 5
      ⟨14553, 15065, 512, 20, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp019_od5_s1_67 :
    pcp019_odBoxOk 5
      ⟨15065, 15577, 512, 19, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp019_od5_s1_68 :
    pcp019_odBoxOk 5
      ⟨15577, 16089, 512, 18, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp019_od5_s1_69 :
    pcp019_odBoxOk 5
      ⟨16089, 17113, 512, 17, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp019_od5_s1_70 :
    pcp019_odBoxOk 5
      ⟨17113, 18137, 512, 15, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp019_od5_s1_71 :
    pcp019_odBoxOk 5
      ⟨18137, 19161, 512, 13, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp019_od5_s1_72 :
    pcp019_odBoxOk 5
      ⟨19161, 20185, 512, 11, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp019_od5_s1_73 :
    pcp019_odBoxOk 5
      ⟨20185, 21209, 512, 9, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp019_od5_s1_74 :
    pcp019_odBoxOk 5
      ⟨21209, 22233, 512, 7, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp019_od5_s1_75 :
    pcp019_odBoxOk 5
      ⟨22233, 23257, 512, 5, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp019_od5_s1_76 :
    pcp019_odBoxOk 5
      ⟨23257, 24576, 512, 3, 3, 0, false⟩ = true := by
  decide +kernel
def pcp019_od5_s1_boxes : List OddFastBox :=
  [⟨3715, 3717, 512, 47, 14, 2, false⟩, ⟨3717, 3721, 512, 41, 14, 1, false⟩,
   ⟨3721, 3729, 512, 41, 13, 1, false⟩, ⟨3729, 3737, 512, 41, 12, 1, false⟩,
   ⟨3737, 3753, 512, 41, 14, 2, false⟩, ⟨3753, 3769, 512, 41, 11, 1, false⟩,
   ⟨3769, 3785, 512, 41, 11, 1, false⟩, ⟨3785, 3801, 512, 41, 10, 1, false⟩,
   ⟨3801, 3817, 512, 41, 10, 1, false⟩, ⟨3817, 3833, 512, 41, 10, 1, false⟩,
   ⟨3833, 3865, 512, 41, 12, 1, false⟩, ⟨3865, 3897, 512, 41, 10, 1, false⟩,
   ⟨3897, 3929, 512, 41, 9, 1, false⟩, ⟨3929, 3961, 512, 41, 9, 1, false⟩,
   ⟨3961, 3993, 512, 41, 9, 1, false⟩, ⟨3993, 4025, 512, 41, 8, 1, false⟩,
   ⟨4025, 4057, 512, 41, 8, 1, false⟩, ⟨4057, 4089, 512, 41, 8, 1, false⟩,
   ⟨4089, 4121, 512, 41, 8, 1, false⟩, ⟨4121, 4185, 512, 40, 10, 1, false⟩,
   ⟨4185, 4249, 512, 40, 8, 1, false⟩, ⟨4249, 4313, 512, 40, 8, 1, false⟩,
   ⟨4313, 4377, 512, 40, 8, 1, false⟩, ⟨4377, 4441, 512, 40, 7, 1, false⟩,
   ⟨4441, 4505, 512, 40, 7, 1, false⟩, ⟨4505, 4569, 512, 40, 7, 1, false⟩,
   ⟨4569, 4633, 512, 40, 7, 1, false⟩, ⟨4633, 4697, 512, 39, 6, 1, false⟩,
   ⟨4697, 4761, 512, 39, 6, 1, false⟩, ⟨4761, 4825, 512, 39, 6, 1, false⟩,
   ⟨4825, 4953, 512, 39, 8, 1, false⟩, ⟨4953, 5081, 512, 39, 7, 1, false⟩,
   ⟨5081, 5209, 512, 39, 7, 1, false⟩, ⟨5209, 5337, 512, 38, 7, 1, false⟩,
   ⟨5337, 5465, 512, 38, 6, 1, false⟩, ⟨5465, 5593, 512, 38, 6, 1, false⟩,
   ⟨5593, 5721, 512, 38, 6, 1, false⟩, ⟨5721, 5849, 512, 37, 6, 1, false⟩,
   ⟨5849, 5977, 512, 37, 6, 1, false⟩, ⟨5977, 6105, 512, 37, 5, 1, false⟩,
   ⟨6105, 6233, 512, 37, 5, 1, false⟩, ⟨6233, 6361, 512, 36, 5, 1, false⟩,
   ⟨6361, 6489, 512, 36, 5, 1, false⟩, ⟨6489, 6617, 512, 36, 5, 1, false⟩,
   ⟨6617, 6873, 512, 36, 7, 1, false⟩, ⟨6873, 7129, 512, 35, 6, 1, false⟩,
   ⟨7129, 7385, 512, 35, 6, 1, false⟩, ⟨7385, 7641, 512, 34, 6, 1, false⟩,
   ⟨7641, 7897, 512, 34, 5, 1, false⟩, ⟨7897, 8153, 512, 33, 5, 1, false⟩,
   ⟨8153, 8409, 512, 33, 5, 1, false⟩, ⟨8409, 8665, 512, 32, 5, 1, false⟩,
   ⟨8665, 8921, 512, 32, 5, 1, false⟩, ⟨8921, 9177, 512, 31, 5, 1, false⟩,
   ⟨9177, 9433, 512, 31, 5, 1, false⟩, ⟨9433, 9689, 512, 30, 6, 0, false⟩,
   ⟨9689, 9945, 512, 30, 6, 0, false⟩, ⟨9945, 10457, 512, 29, 8, 1, false⟩,
   ⟨10457, 10969, 512, 28, 6, 1, false⟩, ⟨10969, 11481, 512, 27, 6, 1, false⟩,
   ⟨11481, 11993, 512, 26, 6, 0, false⟩, ⟨11993, 12505, 512, 25, 6, 0, false⟩,
   ⟨12505, 13017, 512, 24, 5, 0, false⟩, ⟨13017, 13529, 512, 23, 5, 0, false⟩,
   ⟨13529, 14041, 512, 22, 5, 0, false⟩, ⟨14041, 14553, 512, 21, 4, 0, false⟩,
   ⟨14553, 15065, 512, 20, 4, 0, false⟩, ⟨15065, 15577, 512, 19, 4, 0, false⟩,
   ⟨15577, 16089, 512, 18, 4, 0, false⟩, ⟨16089, 17113, 512, 17, 7, 1, false⟩,
   ⟨17113, 18137, 512, 15, 6, 0, false⟩, ⟨18137, 19161, 512, 13, 6, 0, false⟩,
   ⟨19161, 20185, 512, 11, 5, 0, false⟩, ⟨20185, 21209, 512, 9, 5, 0, false⟩,
   ⟨21209, 22233, 512, 7, 4, 0, false⟩, ⟨22233, 23257, 512, 5, 4, 0, false⟩,
   ⟨23257, 24576, 512, 3, 3, 0, false⟩]
theorem pcp019_od5_s1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp019_pPos pcp019_pNeg pcp019_pPosCol pcp019_pNegCol
      1027 1030 2585 2605 2000 5 48 1 24576 512 3715 512 pcp019_od5_s1_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp019_od5_s1_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od5_s1_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od5_s1_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od5_s1_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od5_s1_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od5_s1_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od5_s1_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od5_s1_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od5_s1_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od5_s1_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od5_s1_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od5_s1_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od5_s1_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od5_s1_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od5_s1_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od5_s1_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od5_s1_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od5_s1_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od5_s1_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od5_s1_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od5_s1_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od5_s1_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od5_s1_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od5_s1_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od5_s1_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od5_s1_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od5_s1_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od5_s1_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od5_s1_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od5_s1_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od5_s1_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od5_s1_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od5_s1_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od5_s1_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od5_s1_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od5_s1_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od5_s1_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od5_s1_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od5_s1_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od5_s1_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od5_s1_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od5_s1_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od5_s1_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od5_s1_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od5_s1_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od5_s1_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od5_s1_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od5_s1_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od5_s1_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od5_s1_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od5_s1_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od5_s1_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od5_s1_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od5_s1_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od5_s1_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od5_s1_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od5_s1_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od5_s1_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od5_s1_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od5_s1_59 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od5_s1_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od5_s1_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od5_s1_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od5_s1_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od5_s1_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od5_s1_65 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od5_s1_66 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od5_s1_67 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od5_s1_68 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od5_s1_69 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od5_s1_70 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od5_s1_71 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od5_s1_72 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od5_s1_73 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od5_s1_74 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od5_s1_75 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od5_s1_76 <|
  checkOddSegFast_nil (by decide)

theorem pcp019_od5_s1 :
    OnRect 1027 1030 2585 2605 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp019_alpha 48 1 5
        3715 512 24576 512) :=
  pcp019_oddSeg 5 3715 512 (by decide) 24576 512 (by decide)
    pcp019_od5_s1_boxes rfl pcp019_od5_s1_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
